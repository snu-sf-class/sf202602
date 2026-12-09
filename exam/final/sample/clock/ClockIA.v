From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockI ClockA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClockIA. Section ClockIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Local Notation MA := (ClockA.t R).
  Local Notation MI := ClockI.t.

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_tick :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.tick).
  Admitted.

  Lemma simF_now :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.now).
  Admitted.

  Lemma sim : ClockA.init_cond R ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : ClockA.init_cond R ⊢ ctx_refines MI MA.
  Admitted.
End ClockIA. End ClockIA.
