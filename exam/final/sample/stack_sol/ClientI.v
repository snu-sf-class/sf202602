From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Import StackHdr ClientHdr.

Module ClientI. Section ClientI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].

  Fixpoint main (n : nat) : itree crisE () :=
    match n with
    | 0 => Ret ()
    | S n' =>
      l <- ccallU StackHdr.new tt;;
      v <- trigger (@IO () Z "input" tt);;
      ccallU StackHdr.push (l, v);;;
      r <- ccallU StackHdr.pop l;;
      match r with
      | Some w =>
          trigger (@IO Z () "output" w) ;;;
          main n'
      | None => triggerUB
      end
    end.

  Definition fnsems : fnsemmap :=
    {[fid ClientHdr.main # (msk_real (msk_scp scopes msk_true),
      (None, cfunU ClientHdr.main main))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End ClientI. End ClientI.
