From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Import MemTactics.
From CRIS.exam_stack Require Import StackI StackA.

Set Implicit Arguments.

Module StackIA. Section StackIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Local Notation MA := (StackA.t R).
  Local Notation MI := (StackI.t ★ MemA.t ∅).
  Definition Ist (_ : stateGS Σ) : iProp Σ := True%I.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.new).
  Proof.
    cStartFunSim. unfold StackI.new, StackA.new.
    cStepsS. cStepsT.
    destruct Any.downcast as [[]|]; cStepsT; cStepsS; try done.
    mAllocT as (b) "HEAD".
    iDestruct "HEAD" as "[HEAD _]".
    mStore.
    cForceS (b, 0%Z). cForceS.
    iSplitL "HEAD".
    { iApply stack_empty. iFrame. }
    cStep. iSplit; done.
  Qed.

  Lemma simF_push :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.push).
  Proof.
    cStartFunSim. unfold StackI.push, StackA.push.
    cStepsS. cStepsT.
    destruct Any.downcast as [[head v]|]; cStepsT; cStepsS; try done.
    rename _q into st. destruct head as [hb ho].
    iEval (rewrite stack_unfold) in "ASM".
    iDestruct "ASM" as (p) "[HEAD NODES]".
    mLoad.
    mAllocT as (b) "NODE".
    iDestruct "NODE" as "[VALUE [NEXT _]]".
    mStore. mStore. mStore.
    cForceS. iSplitL "HEAD VALUE NEXT NODES".
    { rewrite stack_unfold. iExists (Vptr (b, 0%Z)). iFrame "HEAD".
      iApply nodes_cons. iFrame "NODES".
      rewrite /mem_points_to /= Z.add_0_r. iFrame.
    }
    cStep. iSplit; done.
  Qed.

  Lemma simF_pop :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.pop).
  Proof.
    cStartFunSim. unfold StackI.pop, StackA.pop.
    cStepsS. cStepsT.
    destruct Any.downcast as [head|]; cStepsT; cStepsS; try done.
    rename _q into st. destruct head as [hb ho].
    iEval (rewrite stack_unfold) in "ASM".
    iDestruct "ASM" as (p) "[HEAD NODES]".
    mLoad.
    destruct st as [|v st].
    - iPoseProof (nodes_nil_inv with "NODES") as "->".
      cStepsT. cForceS. iSplitL "HEAD".
      { iApply stack_empty. iFrame. }
      cStep. iSplit; done.
    - iDestruct (nodes_cons_inv with "NODES") as (l next) "(-> & NODE & TAIL)".
      destruct l as [b ofs].
      iEval (rewrite /mem_points_to /= Z.add_0_r) in "NODE".
      iDestruct "NODE" as "[VALUE [NEXT _]]".
      cStepsT.
      mLoad. mLoad. mStore.
      cStepsT.
      cForceS. iSplitL "HEAD TAIL".
      { rewrite stack_unfold. iExists next. iFrame. }
      cStep. iSplit; done.
  Qed.

  Lemma sim : StackA.init_cond ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - done.
    - iApply simF_new.
    - iApply simF_push.
    - iApply simF_pop.
  Qed.

  Theorem ctxr : StackA.init_cond ⊢ ctx_refines MI MA.
  Proof. iIntros "INIT". iApply main_adequacy. by iApply sim. Qed.
End StackIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_linked :
    StackA.init_cond ⊢
      ctx_refines (StackI.t ★ MemA.t ∅) (StackA.t linked_resources).
  Proof. apply ctxr. Qed.
End Concrete.
End StackIA.
