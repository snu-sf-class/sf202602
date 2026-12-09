From CRIS.common Require Import CRIS.
From CRIS.exam_lib Require Import ExamRes.
From stdpp Require Import sorting.

Set Implicit Arguments.
Local Open Scope nat_scope.

Section Interface.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Record clock_resources := {
    Time : nat -> iProp Σ;
    TimeAuth : nat -> iProp Σ;
    time_persistent : ∀ t, Persistent (Time t);
    time_valid : ∀ old cur, TimeAuth cur -∗ Time old -∗ ⌜old <= cur⌝;
    time_snapshot : ∀ t, TimeAuth t ⊢ TimeAuth t ∗ Time t;
    time_tick : ∀ t, TimeAuth t ==∗ TimeAuth (S t);
  }.
End Interface.

Global Existing Instance time_persistent.

Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* A snapshot remembers a prefix ending at the observed time. *)
  Definition time_own (γ : gname) (t : nat) : iProp Σ :=
    ∃ history : list nat,
      mono_list_lb_own γ history ∗ ⌜last history = Some t⌝.

  (* The authoritative history is sorted, and its last entry is current time. *)
  Definition time_auth_own (γ : gname) (t : nat) : iProp Σ :=
    ∃ history : list nat,
      mono_list_auth_own γ (DfracOwn 1) history ∗
      ⌜Sorted Nat.le history ∧ last history = Some t⌝.

  Global Instance time_own_persistent γ t : Persistent (time_own γ t).
  Proof. apply _. Qed.

  Local Lemma sorted_last_bound (history : list nat) cur :
    Sorted Nat.le history -> last history = Some cur ->
    ∀ old, old ∈ history -> old <= cur.
  Proof.
    intros Hsorted Hlast.
    apply last_Some in Hlast as [prefix ->].
    apply Sorted_StronglySorted in Hsorted; last exact Nat.le_trans.
    apply StronglySorted_app in Hsorted as [Hcross _].
    intros old Hold. apply elem_of_app in Hold as [Hold|Hold].
    - apply (Hcross old cur); first done.
      by apply elem_of_list_singleton.
    - apply elem_of_list_singleton in Hold. lia.
  Qed.

  Lemma time_own_valid γ old cur :
    time_auth_own γ cur -∗ time_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "(%current & AUTH & (%Hsorted & %Hcur)) (%past & SNAP & %Hold)".
    iDestruct (mono_list_auth_lb_own_valid with "AUTH SNAP") as %[_ Hprefix].
    iPureIntro. apply (sorted_last_bound Hsorted Hcur).
    eapply elem_of_prefix; eauto using last_Some_elem_of.
  Qed.

  Lemma time_own_snapshot γ t :
    time_auth_own γ t ⊢ time_auth_own γ t ∗ time_own γ t.
  Proof.
    iIntros "(%history & AUTH & %Hhistory)".
    iPoseProof (mono_list_lb_own_get with "AUTH") as "#SNAP".
    iSplitL "AUTH".
    - iExists history. iFrame. done.
    - iExists history. iFrame "SNAP". iPureIntro. exact (proj2 Hhistory).
  Qed.

  Lemma time_auth_own_tick γ t :
    time_auth_own γ t ==∗ time_auth_own γ (S t).
  Proof.
    iIntros "(%history & AUTH & (%Hsorted & %Hlast))".
    iMod (mono_list_auth_own_update_app [S t] with "AUTH") as "[AUTH _]".
    iModIntro. iExists (history ++ [S t]). iFrame "AUTH". iPureIntro. split.
    - apply Sorted_snoc; first done.
      apply last_Some in Hlast as [prefix ->]. constructor. lia.
    - apply last_snoc.
  Qed.

  (* Provided: package the predicates and their proved laws. *)
  Definition clock_instance (γ : gname) : clock_resources := {|
    Time := time_own γ;
    TimeAuth := time_auth_own γ;
    time_persistent := time_own_persistent γ;
    time_valid := time_own_valid γ;
    time_snapshot := time_own_snapshot γ;
    time_tick := time_auth_own_tick γ;
  |}.

  Lemma clock_resources_alloc :
    ⊢ o=> ∃ R : clock_resources, TimeAuth R 0 ∗ Time R 0.
  Proof.
    iMod (mono_list_own_alloc [0%nat]) as (γ) "[AUTH #SNAP]".
    iExists (clock_instance γ). iModIntro. iSplitL "AUTH".
    - iExists [0%nat]. iFrame "AUTH". iPureIntro. split; repeat constructor.
    - iExists [0%nat]. iFrame "SNAP". done.
  Qed.
End Implementation.
