From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Import StackA ClientHdr ClientI ClientA.

Set Implicit Arguments.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ StackA.t R).
  Definition Ist (_ : stateGS Σ) : iProp Σ := True%I.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof.
    cStartFunSim.
    cStepsS. cStepsT.
    destruct Any.downcast as [n|]; cStepsT; cStepsS; try done.
    iStopProof.
    induction n as [|n IH]; iIntros "IST".
    { cbn [ClientI.main ClientA.main]. cStepsS. cStepsT.
      cStep. iSplit; done. }
    cbn [ClientI.main ClientA.main]. cStepsS. cStepsT.

    (* Inline new and receive ownership of the empty stack. *)
    cInlineT. unfold StackA.new. cStepsT.
    rename _q into head. iRename "GRT" into "STACK".

    (* Both programs read the same input. *)
    cStep.
    cStepsT. cStepsS.

    (* Transfer ownership to push and receive [v]. *)
    cInlineT. unfold StackA.push. cStepsT.
    cForceT ([] : list Z). cForceT.
    iSplitL "STACK"; first done.
    cStepsT. iRename "GRT" into "STACK".

    (* Transfer ownership to pop and receive [] and [Some v]. *)
    cInlineT. unfold StackA.pop. cStepsT.
    cForceT [ret]. cForceT.
    iSplitL "STACK"; first done.
    cStepsT.

    (* The popped value is exactly the input, so the outputs match. *)
    cStep. cStepsS. cStepsT.
    iApply IH. iExact "IST".
  Qed.

  Lemma sim : ClientA.init_cond ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - done.
    - iApply simF_main.
  Qed.

  Theorem ctxr : ClientA.init_cond ⊢ ctx_refines MI MA.
  Proof. iIntros "INIT". iApply main_adequacy. by iApply sim. Qed.
End ClientIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_linked :
    ClientA.init_cond ⊢
      ctx_refines (ClientI.t ★ StackA.t linked_resources) ClientA.t.
  Proof. apply ctxr. Qed.
End Concrete.
End ClientIA.
