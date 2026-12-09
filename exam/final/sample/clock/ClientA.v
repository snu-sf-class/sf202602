From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClientHdr ClockRes.

Set Implicit Arguments.

Module ClientA. Section ClientA.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].
  Definition main (_ : ()) : itree crisE () := Ret tt.

  Definition fnsems : fnsemmap :=
    {[fid ClientHdr.main # (msk_scp scopes msk_true,
        (None, cfunU ClientHdr.main main))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  (* A starting snapshot lets the client make its first call to now. *)
  Definition init_cond (R : clock_resources) : iProp Σ := Time R 0.
  Definition t := SMod.to_mod ∅ smod.
End ClientA. End ClientA.
