From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Export ClockHdr ClockRes.

Set Implicit Arguments.

Module ClockA. Section ClockA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Definition scopes := [ClockHdr.mn].

  Definition tick (_ : ()) : itree crisE () := Ret tt.

  Definition now (_ : ()) : itree crisE nat :=
    old <- trigger (Take nat);;
    trigger (Assume (Time R old));;;
    cur <- trigger (Choose nat);;
    trigger (Guarantee (Time R cur ∗ ⌜(old <= cur)%nat⌝));;;
    Ret cur.

  Definition fnsems : fnsemmap :=
    {[fid ClockHdr.tick # (msk_scp scopes msk_true,
        (None, cfunU ClockHdr.tick tick));
      fid ClockHdr.now # (msk_scp scopes msk_true,
        (None, cfunU ClockHdr.now now))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond : iProp Σ := TimeAuth R 0.
  Definition t := SMod.to_mod ∅ smod.
End ClockA. End ClockA.
