From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockA ClientHdr ClientI ClientA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ ClockA.t R).

  (* Keep the persistent initial snapshot available for every client call. *)
  Definition Ist (_ : stateGS Σ) : iProp Σ := Time R 0.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof.
    cStartFunSim. unfold ClientI.main, ClientA.main.
    cStepsS. cStepsT.
    destruct Any.downcast as [[]|]; cStepsT; cStepsS; try done.
    iDestruct "IST" as "#ZERO".

    (* The first call returns a snapshot of old. *)
    cInlineT. unfold ClockA.now. cStepsT.
    cForceT 0. cForceT. iSplitR; first done.
    cStepsT. rename _q into old.
    iDestruct "GRT" as "[#OLD _]".

    (* The abstract tick does not need any resource. *)
    cInlineT. unfold ClockA.tick. cStepsT.

    (* The old snapshot is persistent and can be passed to now. *)
    cInlineT. unfold ClockA.now. cStepsT.
    cForceT old. cForceT. iSplitR; first done.
    cStepsT. rename _q into new.
    iDestruct "GRT" as "[#NEW %Hle]".
    rewrite (proj2 (Nat.leb_le old new) Hle). cStepsT.
    cStep. iSplit; done.
  Qed.

  Lemma sim : ClientA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - done.
    - iApply simF_main.
  Qed.

  Theorem ctxr : ClientA.init_cond R ⊢ ctx_refines MI MA.
  Proof. iIntros "INIT". iApply main_adequacy. by iApply sim. Qed.
End ClientIA. End ClientIA.
