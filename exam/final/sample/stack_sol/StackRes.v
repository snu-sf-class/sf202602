From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Export MemA.
From CRIS.exam_stack Require Export StackHdr.

Set Implicit Arguments.

Section StackRes.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  (* [head] is the address of the mutable head cell; [p] is its contents. *)
  Record stack_resources := {
    Nodes : val -> list Z -> iProp Σ;
    nodes_nil : True ⊢ Nodes Vnullptr [];
    nodes_nil_inv : ∀ p, Nodes p [] ⊢ ⌜p = Vnullptr⌝;
    nodes_cons_inv : ∀ p v st,
      Nodes p (v :: st) ⊢
        ∃ l next, ⌜p = Vptr l⌝ ∗
          l |-> [Vint v; next] ∗ Nodes next st;
    nodes_cons : ∀ l next v st,
      l |-> [Vint v; next] ∗ Nodes next st ⊢
        Nodes (Vptr l) (v :: st);
  }.

  Definition Stack (R : stack_resources) (head : StackHdr.loc)
      (st : list Z) : iProp Σ :=
    ∃ p, head ↦ p ∗ Nodes R p st.

  Lemma stack_unfold (R : stack_resources) head st :
    Stack R head st = (∃ p, head ↦ p ∗ Nodes R p st)%I.
  Proof. reflexivity. Qed.

  Lemma stack_empty (R : stack_resources) head :
    head ↦ Vnullptr ⊢ Stack R head [].
  Proof.
    iIntros "HEAD". iExists Vnullptr. iFrame.
    iApply nodes_nil. done.
  Qed.

  (* Exercise: define the list resource by structural recursion on [st]. *)
  Fixpoint linked_nodes (p : val) (st : list Z) : iProp Σ :=
    match st with
    | [] => ⌜p = Vnullptr⌝%I
    | v :: st' =>
        (∃ l next, ⌜p = Vptr l⌝ ∗
          l |-> [Vint v; next] ∗ linked_nodes next st')%I
    end.

  Lemma linked_nodes_nil : True ⊢ linked_nodes Vnullptr [].
  Proof. simpl. eauto. Qed.

  Lemma linked_nodes_nil_inv p : linked_nodes p [] ⊢ ⌜p = Vnullptr⌝.
  Proof. simpl. eauto. Qed.

  Lemma linked_nodes_cons_inv p v st :
    linked_nodes p (v :: st) ⊢
      ∃ l next, ⌜p = Vptr l⌝ ∗
        l |-> [Vint v; next] ∗ linked_nodes next st.
  Proof. simpl. eauto. Qed.

  Lemma linked_nodes_cons l next v st :
    l |-> [Vint v; next] ∗ linked_nodes next st ⊢
      linked_nodes (Vptr l) (v :: st).
  Proof. iIntros "[NODE TAIL]". iExists l, next. by iFrame. Qed.

  Definition linked_resources : stack_resources := {|
    Nodes := linked_nodes;
    nodes_nil := linked_nodes_nil;
    nodes_nil_inv := linked_nodes_nil_inv;
    nodes_cons_inv := linked_nodes_cons_inv;
    nodes_cons := linked_nodes_cons;
  |}.
End StackRes.
