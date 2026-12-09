From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockI ClockA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClockIA. Section ClockIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Local Notation MA := (ClockA.t R).
  Local Notation MI := ClockI.t.

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    ∃ t : nat, ClockI.v_time ↦tgt t↑ ∗ TimeAuth R t.

  Lemma simF_tick :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.tick).
  Proof.
    cStartFunSim. unfold ClockI.tick, ClockA.tick.
    cStepsS. cStepsT.
    destruct Any.downcast as [[]|]; cStepsT; cStepsS; try done.
    iDestruct "IST" as (t) "[CLOCK AUTH]".
    cStepsT.
    iMod (time_tick with "AUTH") as "AUTH".
    cStep. iSplit; first done.
    iExists (S t). iFrame.
  Qed.

  Lemma simF_now :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.now).
  Proof.
    cStartFunSim. unfold ClockI.now, ClockA.now.
    cStepsS. cStepsT.
    destruct Any.downcast as [[]|]; cStepsT; cStepsS; try done.
    rename _q into old. iRename "ASM" into "OLD".
    iDestruct "IST" as (cur) "[CLOCK AUTH]".
    iPoseProof (time_valid with "AUTH OLD") as "%Hle".
    iDestruct (time_snapshot with "AUTH") as "[AUTH #TIME]".
    cStepsT.
    cForceS cur. cForceS. iSplitR.
    { iFrame "TIME". done. }
    cStep. iSplit; first done.
    iExists cur. iFrame.
  Qed.

  Lemma sim : ClockA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - iPoseProof (state_init_tgt_acc _ _ ClockI.v_time with "TGT") as
        (ov) "(%Htime & CLOCK & _)".
      { set_solver. }
      simpl_map. subst ov. iExists 0. iFrame.
    - iApply simF_tick.
    - iApply simF_now.
  Qed.

  Theorem ctxr : ClockA.init_cond R ⊢ ctx_refines MI MA.
  Proof. iIntros "INIT". iApply main_adequacy. by iApply sim. Qed.
End ClockIA. End ClockIA.
