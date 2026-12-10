From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Import MemTactics.
From CRIS.exam_stack Require Import StackI StackA.

Set Implicit Arguments.

Module StackIA. Section StackIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Local Notation MA := (StackA.t R).
  Local Notation MI := (StackI.t ★ MemA.t ∅).

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.new).
  Admitted.

  Lemma simF_push :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.push).
  Admitted.

  Lemma simF_pop :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.pop).
  Admitted.

  Lemma sim : StackA.init_cond ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : StackA.init_cond ⊢ ctx_refines MI MA.
  Proof. iIntros "INIT". iApply main_adequacy. by iApply sim. Qed.
End StackIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_linked :
    StackA.init_cond ⊢
      ctx_refines (StackI.t ★ MemA.t ∅) (StackA.t linked_resources).
  Admitted.
End Concrete.
End StackIA.
