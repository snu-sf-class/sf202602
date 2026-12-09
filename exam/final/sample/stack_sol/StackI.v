From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Import StackHdr.

Module StackI. Section StackI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].

  Definition new (_ : ()) : itree crisE StackHdr.loc :=
    'p : val <- ccallU MemHdr.alloc [Vint 1];;
    l <- (unptr p)?;;
    '_ : val <- ccallU MemHdr.store [Vptr l; Vint 0];;
    Ret l.

  Definition push (arg : StackHdr.loc * Z) : itree crisE () :=
    let '(l, v) := arg in
    'head : val <- ccallU MemHdr.load [Vptr l];;
    'p : val <- ccallU MemHdr.alloc [Vint 2];;
    n <- (unptr p)?;;
    '_ : val <- ccallU MemHdr.store [Vptr n; Vint v];;
    '_ : val <- ccallU MemHdr.store [Vptr (n.1, n.2 + 1)%Z; head];;
    '_ : val <- ccallU MemHdr.store [Vptr l; Vptr n];;
    Ret tt.

  Definition pop (l : StackHdr.loc) : itree crisE (option Z) :=
    'head : val <- ccallU MemHdr.load [Vptr l];;
    match head with
    | Vint 0 => Ret None
    | Vptr n =>
        'v : val <- ccallU MemHdr.load [Vptr n];;
        'next : val <- ccallU MemHdr.load [Vptr (n.1, n.2 + 1)%Z];;
        '_ : val <- ccallU MemHdr.store [Vptr l; next];;
        z <- (unint v)?;;
        Ret (Some z)
    | _ => triggerUB
    end.

  Definition fnsems : fnsemmap :=
    {[fid StackHdr.new # (msk_real (msk_scp scopes msk_true), (None, cfunU StackHdr.new new));
      fid StackHdr.push # (msk_real (msk_scp scopes msk_true), (None, cfunU StackHdr.push push));
      fid StackHdr.pop # (msk_real (msk_scp scopes msk_true), (None, cfunU StackHdr.pop pop))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End StackI. End StackI.
