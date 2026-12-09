From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Export StackHdr StackRes.

Set Implicit Arguments.

Module StackA. Section StackA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Definition scopes : list string := [].

  Definition new (_ : ()) : itree crisE StackHdr.loc :=
    head <- trigger (Choose StackHdr.loc);;
    trigger (Guarantee (Stack R head []));;;
    Ret head.

  Definition push (arg : StackHdr.loc * Z) : itree crisE () :=
    let '(head, v) := arg in
    st <- trigger (Take (list Z));;
    trigger (Assume (Stack R head st));;;
    trigger (Guarantee (Stack R head (v :: st)));;;
    Ret tt.

  Definition pop (head : StackHdr.loc) : itree crisE (option Z) :=
    st <- trigger (Take (list Z));;
    trigger (Assume (Stack R head st));;;
    match st with
    | [] =>
        trigger (Guarantee (Stack R head []));;;
        Ret None
    | v :: st' =>
        trigger (Guarantee (Stack R head st'));;;
        Ret (Some v)
    end.

  Definition fnsems : fnsemmap :=
    {[fid StackHdr.new # (msk_scp scopes msk_true, (None, cfunU StackHdr.new new));
      fid StackHdr.push # (msk_scp scopes msk_true, (None, cfunU StackHdr.push push));
      fid StackHdr.pop # (msk_scp scopes msk_true, (None, cfunU StackHdr.pop pop))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond : iProp Σ := emp.
  Definition t := SMod.to_mod ∅ smod.
End StackA. End StackA.
