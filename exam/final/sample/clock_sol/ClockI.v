From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockHdr.

Module ClockI. Section ClockI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes := [ClockHdr.mn].
  Definition v_time := ClockHdr.mn ↯ "time".

  Definition tick (_ : ()) : itree crisE () :=
    't : nat <- cgetU v_time;;
    cput v_time (S t);;;
    Ret tt.

  Definition now (_ : ()) : itree crisE nat :=
    't : nat <- cgetU v_time;;
    Ret t.

  Definition fnsems : fnsemmap :=
    {[fid ClockHdr.tick # (msk_real (msk_scp scopes msk_true),
        (None, cfunU ClockHdr.tick tick));
      fid ClockHdr.now # (msk_real (msk_scp scopes msk_true),
        (None, cfunU ClockHdr.now now))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := {[v_time # (0%nat)↑]};
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End ClockI. End ClockI.
