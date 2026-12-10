From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Import ClientHdr.

Module ClientA. Section ClientA.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].

  Fixpoint main (n : nat) : itree crisE () :=
    match n with
    | 0 => Ret ()
    | S n' =>
        v <- trigger (@IO () Z "input" tt);;
        trigger (@IO Z () "output" v);;;
        main n'
    end.

  Definition fnsems : fnsemmap :=
    {[fid ClientHdr.main # (msk_scp scopes msk_true,
      (None, cfunU ClientHdr.main main))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond : iProp Σ := emp.
  Definition t := SMod.to_mod ∅ smod.
End ClientA. End ClientA.
