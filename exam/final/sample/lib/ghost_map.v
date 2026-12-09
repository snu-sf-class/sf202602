(** A "ghost map" (or "ghost heap") with a proposition controlling authoritative
ownership of the entire heap, and a "points-to-like" proposition for (mutable,
fractional, or persistent read-only) ownership of individual elements. *)
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From iris.algebra Require Import gmap_view.
From iris.algebra Require Export dfrac.
From CRIS.iris_system Require Export own.

(** The CMRA we need.
FIXME: This is intentionally discrete-only, but
should we support setoids via [Equiv]? *)
Class ghost_mapG (Σ : GRA) (K V : Type) `{Countable K} := GhostMapG {
  #[local] ghost_map_inG :: inG (gmap_viewR K (agreeR (leibnizO V))) Σ;
}.
Global Arguments ghost_mapG _ _ _ {_} {_}.

Definition ghost_mapΣ (K V : Type) `{Countable K} : GRA :=
  #[gmap_viewR K (agreeR (leibnizO V))].

Global Instance subG_ghost_mapΣ Σ (K V : Type) `{Countable K} :
  subG (ghost_mapΣ K V) Σ → ghost_mapG Σ K V.
Proof. solve_inG. Qed.

Section definitions.
  Context `{Countable K}.
  Context `{!ghost_mapG Σ K V}.

  Local Definition ghost_map_auth_def
      (γ : gname) (dq : dfrac) (m : gmap K V) : iProp Σ :=
    own γ (gmap_view_auth (V:=agreeR $ leibnizO V) dq (to_agree <$> m)).
  Local Definition ghost_map_auth_aux : seal (@ghost_map_auth_def).
  Proof. by eexists. Qed.
  Definition ghost_map_auth := ghost_map_auth_aux.(unseal).
  Local Definition ghost_map_auth_unseal :
    @ghost_map_auth = @ghost_map_auth_def := ghost_map_auth_aux.(seal_eq).

  Local Definition ghost_map_elem_def
      (γ : gname) (k : K) (dq : dfrac) (v : V) : iProp Σ :=
    own γ (gmap_view_frag (V:=agreeR $ leibnizO V) k dq (to_agree v)).
  Local Definition ghost_map_elem_aux : seal (@ghost_map_elem_def).
  Proof. by eexists. Qed.
  Definition ghost_map_elem := ghost_map_elem_aux.(unseal).
  Local Definition ghost_map_elem_unseal :
    @ghost_map_elem = @ghost_map_elem_def := ghost_map_elem_aux.(seal_eq).
End definitions.

Notation "γ ↪●MAP dq m" := (ghost_map_auth γ dq m)
  (at level 20, dq custom dfrac at level 1,
   format "γ  ↪●MAP dq  m") : bi_scope.
Notation "γ ↪◯MAP[ k ] dq v" := (ghost_map_elem γ k dq v)
  (at level 20, dq custom dfrac at level 1,
   format "γ  ↪◯MAP[ k ] dq  v") : bi_scope.

(* Compatibility aliases. Do not use for new code.
These will eventually be deprecated and removed. *)
Notation ghost_map_auth_frac :=
  (λ γ q m, ghost_map_auth γ (DfracOwn q) m) (only parsing).
Notation "k ↪[ γ ] dq v" := (ghost_map_elem γ k dq v)
  (at level 20, γ at level 50, dq custom dfrac at level 1,
   only parsing) : bi_scope.

Local Ltac unseal := rewrite
  ?ghost_map_auth_unseal /ghost_map_auth_def
  ?ghost_map_elem_unseal /ghost_map_elem_def.

Section lemmas.
  Context `{Countable K}.
  Context `{!ghost_mapG Σ K V}.
  Implicit Types (k : K) (v : V) (dq : dfrac) (q : Qp) (m : gmap K V).

  (** * Lemmas about the map elements *)
  Global Instance ghost_map_elem_timeless k γ dq v : Timeless (γ ↪◯MAP[k]{dq} v).
  Proof. unseal. apply _. Qed.
  Global Instance ghost_map_elem_persistent k γ v : Persistent (γ ↪◯MAP[k]□ v).
  Proof. unseal. apply _. Qed.
  Global Instance ghost_map_elem_fractional k γ v :
    Fractional (λ q, γ ↪◯MAP[k]{#q} v)%I.
  Proof. unseal=> p q. rewrite -own_op -gmap_view_frag_add agree_idemp //. Qed.
  Global Instance ghost_map_elem_as_fractional k γ q v :
    AsFractional (γ ↪◯MAP[k]{#q} v) (λ q, γ ↪◯MAP[k]{#q} v)%I q.
  Proof. split; first done. apply _. Qed.

  (* Unlike Iris own_unit, CRIS cannot supply ownership for an empty map
     at an arbitrary name. Callers handle the empty case separately. *)
  Local Lemma ghost_map_elems_unseal γ m dq :
    m ≠ ∅ →
    ([∗ map] k ↦ v ∈ m, γ ↪◯MAP[k]{dq} v) ⊢
    own γ ([^op map] k↦v ∈ m,
      gmap_view_frag (V:=agreeR (leibnizO V)) k dq (to_agree v)).
  Proof. unseal. intros Hne. by rewrite big_opM_own. Qed.

  Lemma ghost_map_elem_valid k γ dq v : γ ↪◯MAP[k]{dq} v -∗ ⌜✓ dq⌝.
  Proof.
    unseal. iIntros "Helem".
    iDestruct (own_valid with "Helem") as %?%gmap_view_frag_valid.
    naive_solver.
  Qed.
  Lemma ghost_map_elem_valid_2 k γ dq1 dq2 v1 v2 :
    γ ↪◯MAP[k]{dq1} v1 -∗ γ ↪◯MAP[k]{dq2} v2 -∗ ⌜✓ (dq1 ⋅ dq2) ∧ v1 = v2⌝.
  Proof.
    unseal. iIntros "H1 H2".
    iCombine "H1 H2" gives %[? Hag]%gmap_view_frag_op_valid.
    rewrite to_agree_op_valid_L in Hag. done.
  Qed.
  Lemma ghost_map_elem_agree k γ dq1 dq2 v1 v2 :
    γ ↪◯MAP[k]{dq1} v1 -∗ γ ↪◯MAP[k]{dq2} v2 -∗ ⌜v1 = v2⌝.
  Proof.
    iIntros "Helem1 Helem2".
    iDestruct (ghost_map_elem_valid_2 with "Helem1 Helem2") as %[_ ?].
    done.
  Qed.

  Global Instance ghost_map_elem_combine_gives γ k v1 dq1 v2 dq2 :
    CombineSepGives (γ ↪◯MAP[k]{dq1} v1) (γ ↪◯MAP[k]{dq2} v2)
      ⌜✓ (dq1 ⋅ dq2) ∧ v1 = v2⌝.
  Proof.
    rewrite /CombineSepGives. iIntros "[H1 H2]".
    iDestruct (ghost_map_elem_valid_2 with "H1 H2") as %[H1 H2].
    eauto.
  Qed.

  Lemma ghost_map_elem_combine k γ dq1 dq2 v1 v2 :
    γ ↪◯MAP[k]{dq1} v1 -∗
    γ ↪◯MAP[k]{dq2} v2 -∗
    γ ↪◯MAP[k]{dq1 ⋅ dq2} v1 ∗ ⌜v1 = v2⌝.
  Proof.
    iIntros "Hl1 Hl2". iDestruct (ghost_map_elem_agree with "Hl1 Hl2") as %->.
    unseal. iCombine "Hl1 Hl2" as "Hl". rewrite agree_idemp. eauto with iFrame.
  Qed.

  Global Instance ghost_map_elem_combine_as k γ dq1 dq2 v1 v2 :
    CombineSepAs (γ ↪◯MAP[k]{dq1} v1) (γ ↪◯MAP[k]{dq2} v2)
                 (γ ↪◯MAP[k]{dq1 ⋅ dq2} v1) | 60.
    (* higher cost than the Fractional instance [combine_sep_fractional_bwd],
       which kicks in for #qs *)
  Proof.
    rewrite /CombineSepAs. iIntros "[H1 H2]".
    iDestruct (ghost_map_elem_combine with "H1 H2") as "[$ _]".
  Qed.

  Lemma ghost_map_elem_frac_ne γ k1 k2 dq1 dq2 v1 v2 :
    ¬ ✓ (dq1 ⋅ dq2) → γ ↪◯MAP[k1]{dq1} v1 -∗ γ ↪◯MAP[k2]{dq2} v2 -∗ ⌜k1 ≠ k2⌝.
  Proof.
    iIntros (?) "H1 H2"; iIntros (->).
    by iCombine "H1 H2" gives %[??].
  Qed.
  Lemma ghost_map_elem_ne γ k1 k2 dq2 v1 v2 :
    γ ↪◯MAP[k1] v1 -∗ γ ↪◯MAP[k2]{dq2} v2 -∗ ⌜k1 ≠ k2⌝.
  Proof. apply ghost_map_elem_frac_ne. apply: exclusive_l. Qed.

  (** Make an element read-only. *)
  Lemma ghost_map_elem_persist k γ dq v :
    γ ↪◯MAP[k]{dq} v ==∗ γ ↪◯MAP[k]□ v.
  Proof. unseal. iApply own_update. apply gmap_view_frag_persist. Qed.

  (* Iris's unpersist rule requires own_updateP, which CRIS does not expose. *)

  (** * Lemmas about [ghost_map_auth] *)
  (* CRIS allocation cannot restrict fresh names to an arbitrary infinite
     predicate. The ordinary allocation rules use its o=> modality. *)
  Lemma ghost_map_alloc m :
    ⊢ o=> ∃ γ, γ ↪●MAP m ∗ [∗ map] k ↦ v ∈ m, γ ↪◯MAP[k] v.
  Proof.
    unseal.
    iMod (own_alloc
      (gmap_view_auth (V:=agreeR (leibnizO V)) (DfracOwn 1) ∅))
      as (γ) "Hauth".
    { apply gmap_view_auth_valid. }
    iExists γ.
    rewrite -big_opM_own_1 -own_op.
    iMod (own_update with "Hauth") as "$"; last done.
    etrans; first apply (gmap_view_alloc_big _ (to_agree <$> m) (DfracOwn 1)).
    - apply map_disjoint_empty_r.
    - done.
    - by apply map_Forall_fmap.
    - rewrite right_id big_opM_fmap. done.
  Qed.
  Lemma ghost_map_alloc_empty :
    ⊢ o=> ∃ γ, γ ↪●MAP (∅ : gmap K V).
  Proof.
    intros. iMod (ghost_map_alloc ∅) as (γ) "(Hauth & _)"; eauto.
  Qed.

  Global Instance ghost_map_auth_timeless γ dq m : Timeless (γ ↪●MAP{dq} m).
  Proof. unseal. apply _. Qed.
  Global Instance ghost_map_persistent γ m : Timeless (γ ↪●MAP□ m).
  Proof. unseal. apply _. Qed.
  Global Instance ghost_map_auth_fractional γ m : Fractional (λ q, γ ↪●MAP{#q} m)%I.
  Proof. intros p q. unseal. rewrite -own_op -gmap_view_auth_dfrac_op //. Qed.
  Global Instance ghost_map_auth_as_fractional γ q m :
    AsFractional (γ ↪●MAP{#q} m) (λ q, γ ↪●MAP{#q} m)%I q.
  Proof. split; first done. apply _. Qed.

  Lemma ghost_map_auth_valid γ dq m : γ ↪●MAP{dq} m -∗ ⌜✓ dq⌝%Qp.
  Proof.
    unseal. iIntros "Hauth".
    iDestruct (own_valid with "Hauth") as %?%gmap_view_auth_dfrac_valid.
    done.
  Qed.
  Lemma ghost_map_auth_valid_2 γ dq1 dq2 m1 m2 :
    γ ↪●MAP{dq1} m1 -∗ γ ↪●MAP{dq2} m2 -∗ ⌜✓ (dq1 ⋅ dq2) ∧ m1 = m2⌝.
  Proof.
    unseal. iIntros "H1 H2".
    (* We need to explicitly specify the Inj instances instead of
    using inj _ since we need to specify [leibnizO] for [to_agree_inj]. *)
    iCombine "H1 H2" gives %[? ?%(map_fmap_equiv_inj _
      (to_agree_inj (A:=(leibnizO _))))]%gmap_view_auth_dfrac_op_valid.
    iPureIntro. split; first done. by fold_leibniz.
  Qed.
  Lemma ghost_map_auth_agree γ dq1 dq2 m1 m2 :
    γ ↪●MAP{dq1} m1 -∗ γ ↪●MAP{dq2} m2 -∗ ⌜m1 = m2⌝.
  Proof.
    iIntros "H1 H2".
    iDestruct (ghost_map_auth_valid_2 with "H1 H2") as %[_ ?].
    done.
  Qed.

  Lemma ghost_map_auth_persist γ dq m :
    γ ↪●MAP{dq} m ==∗ γ ↪●MAP□ m.
  Proof. unseal. iApply own_update. apply gmap_view_auth_persist. Qed.

  (* Recovering a fraction from discarded authority also requires own_updateP. *)

  (** * Lemmas about the interaction of [ghost_map_auth] with the elements *)
  Lemma ghost_map_lookup {γ dq m k dq' v} :
    γ ↪●MAP{dq} m -∗ γ ↪◯MAP[k]{dq'} v -∗ ⌜m !! k = Some v⌝.
  Proof.
    unseal. iIntros "Hauth Hel".
    iCombine "Hauth Hel" gives
      %(av' & _ & _ & Hav' & _ & Hincl)%gmap_view_both_dfrac_valid_discrete_total.
    iPureIntro.
    apply lookup_fmap_Some in Hav' as [v' [<- Hv']].
    (* FIXME: Why do we need [(SI:=natSI) (A:=leibnizO V)]
    https://gitlab.mpi-sws.org/iris/stdpp/-/merge_requests/555 seems to resolve
    the problem? *)
    apply (to_agree_included_L (SI:=natSI) (A:=leibnizO V)) in Hincl.
    by rewrite Hincl.
  Qed.

  Global Instance ghost_map_lookup_combine_gives_1 {γ dq m k dq' v} :
    CombineSepGives (γ ↪●MAP{dq} m) (γ ↪◯MAP[k]{dq'} v) ⌜m !! k = Some v⌝.
  Proof.
    rewrite /CombineSepGives. iIntros "[H1 H2]".
    iDestruct (ghost_map_lookup with "H1 H2") as %->. eauto.
  Qed.

  Global Instance ghost_map_lookup_combine_gives_2 {γ dq m k dq' v} :
    CombineSepGives (γ ↪◯MAP[k]{dq} v) (γ ↪●MAP{dq'} m) ⌜m !! k = Some v⌝.
  Proof.
    rewrite /CombineSepGives comm. apply ghost_map_lookup_combine_gives_1.
  Qed.

  Lemma ghost_map_insert {γ m} k v :
    m !! k = None →
    γ ↪●MAP m ==∗ γ ↪●MAP <[k:=v]> m ∗ γ ↪◯MAP[k] v.
  Proof.
    unseal. intros Hm. rewrite -own_op.
    iApply own_update. rewrite fmap_insert. apply: gmap_view_alloc; [|done..].
    rewrite lookup_fmap Hm //.
  Qed.
  Lemma ghost_map_insert_persist {γ m} k v :
    m !! k = None →
    γ ↪●MAP m ==∗ γ ↪●MAP <[k:=v]> m ∗ γ ↪◯MAP[k]□ v.
  Proof.
    iIntros (?) "Hauth".
    iMod (ghost_map_insert k with "Hauth") as "[$ Helem]"; first done.
    iApply ghost_map_elem_persist. done.
  Qed.

  Lemma ghost_map_delete {γ m k v} :
    γ ↪●MAP m -∗ γ ↪◯MAP[k] v ==∗ γ ↪●MAP delete k m.
  Proof.
    unseal. iApply bi.wand_intro_r. rewrite -own_op.
    iApply own_update. rewrite fmap_delete. apply: gmap_view_delete.
  Qed.

  Lemma ghost_map_update {γ m k v} w :
    γ ↪●MAP m -∗ γ ↪◯MAP[k] v ==∗ γ ↪●MAP <[k:=w]> m ∗ γ ↪◯MAP[k] w.
  Proof.
    unseal. iApply bi.wand_intro_r. rewrite -!own_op.
    iApply own_update. rewrite fmap_insert. apply: gmap_view_replace; done.
  Qed.

  (** Big-op versions of above lemmas *)
  Lemma ghost_map_lookup_big {γ dq m dq'} m0 :
    γ ↪●MAP{dq} m -∗
    ([∗ map] k↦v ∈ m0, γ ↪◯MAP[k]{dq'} v) -∗
    ⌜m0 ⊆ m⌝.
  Proof.
    iIntros "Hauth Hfrag". rewrite map_subseteq_spec. iIntros (k v Hm0).
    iDestruct (ghost_map_lookup with "Hauth [Hfrag]") as %->.
    { rewrite big_sepM_lookup; done. }
    done.
  Qed.

  Lemma ghost_map_insert_big {γ m} m' :
    m' ##ₘ m →
    γ ↪●MAP m ==∗
    γ ↪●MAP (m' ∪ m) ∗ [∗ map] k ↦ v ∈ m', γ ↪◯MAP[k] v.
  Proof.
    unseal. intros ?. rewrite -big_opM_own_1 -own_op. iApply own_update.
    etrans; first apply: (gmap_view_alloc_big _ (to_agree <$> m') (DfracOwn 1)).
    - apply map_disjoint_fmap. done.
    - done.
    - by apply map_Forall_fmap.
    - rewrite map_fmap_union big_opM_fmap. done.
  Qed.
  Lemma ghost_map_insert_persist_big {γ m} m' :
    m' ##ₘ m →
    γ ↪●MAP m ==∗
    γ ↪●MAP (m' ∪ m) ∗ [∗ map] k ↦ v ∈ m', γ ↪◯MAP[k]□ v.
  Proof.
    iIntros (Hdisj) "Hauth".
    iMod (ghost_map_insert_big m' with "Hauth") as "[$ Helem]"; first done.
    iApply big_sepM_bupd. iApply (big_sepM_impl with "Helem").
    iIntros "!#" (k v) "_". iApply ghost_map_elem_persist.
  Qed.

  Lemma ghost_map_delete_big {γ m} m0 :
    γ ↪●MAP m -∗
    ([∗ map] k↦v ∈ m0, γ ↪◯MAP[k] v) ==∗
    γ ↪●MAP (m ∖ m0).
  Proof.
    destruct (decide (m0 = ∅)) as [->|Hne].
    { rewrite big_sepM_empty map_difference_empty. iIntros "$ _". done. }
    iIntros "Hauth Hfrag".
    iDestruct (ghost_map_elems_unseal _ _ _ Hne with "Hfrag") as "Hfrag".
    unseal. iApply (own_update_2 with "Hauth Hfrag").
    rewrite map_fmap_difference.
    etrans; last apply: gmap_view_delete_big.
    rewrite big_opM_fmap. done.
  Qed.

  Theorem ghost_map_update_big {γ m} m0 m1 :
    dom m0 = dom m1 →
    γ ↪●MAP m -∗
    ([∗ map] k↦v ∈ m0, γ ↪◯MAP[k] v) ==∗
    γ ↪●MAP (m1 ∪ m) ∗ [∗ map] k↦v ∈ m1, γ ↪◯MAP[k] v.
  Proof.
    intros Hdom. destruct (decide (m0 = ∅)) as [->|Hne].
    { assert (m1 = ∅) as ->.
      { apply dom_empty_inv_L. by rewrite -Hdom dom_empty_L. }
      rewrite !big_sepM_empty left_id_L. iIntros "$ _". done.
    }
    iIntros "Hauth Hfrag".
    iDestruct (ghost_map_elems_unseal _ _ _ Hne with "Hfrag") as "Hfrag".
    unseal. rewrite -big_opM_own_1 -own_op.
    iApply (own_update_2 with "Hauth Hfrag").
    rewrite map_fmap_union.
    rewrite -!(big_opM_fmap to_agree (λ k, gmap_view_frag k (DfracOwn 1))).
    apply: gmap_view_replace_big.
    - rewrite !dom_fmap_L. done.
    - by apply map_Forall_fmap.
  Qed.

End lemmas.

(* CRIS resource-class transport, without syntactic predicates. *)
From CRIS.iris_system Require Import sProp.

Global Instance subG_ghost_mapΓ `{Countable K} {V} {Γ : HRA} :
  subG (ghost_mapΣ K V) Γ → ghost_mapG Γ K V.
Proof. solve_inG. Qed.

Global Instance subHG_ghost_map `{Countable K} {V Γ Σ} :
  subHG Γ Σ → ghost_mapG Γ K V → ghost_mapG Σ K V.
Proof. intros ? []. constructor. apply _. Defined.
