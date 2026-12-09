From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockA ClientHdr ClientI ClientA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ ClockA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Admitted.

  Lemma sim : ClientA.init_cond R ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : ClientA.init_cond R ⊢ ctx_refines MI MA.
  Admitted.
End ClientIA. End ClientIA.
