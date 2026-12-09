From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Import StackA ClientHdr ClientI ClientA.

Set Implicit Arguments.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ StackA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Admitted.

  Lemma sim : ClientA.init_cond ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : ClientA.init_cond ⊢ ctx_refines MI MA.
  Admitted.
End ClientIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_linked :
    ClientA.init_cond ⊢
      ctx_refines (ClientI.t ★ StackA.t linked_resources) ClientA.t.
  Admitted.
End Concrete.
End ClientIA.
