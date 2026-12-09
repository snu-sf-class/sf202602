(** Supplied resource environment for the exam. This file is not an exercise.
    It offers both libraries without prescribing which one an exercise uses.
    The class contains only supported resource inclusions, not logical axioms. *)
From CRIS.exam_lib Require Export mono_list ghost_map.

Class examG (Σ : GRA) := {
  #[global] exam_listG :: mono_listG nat Σ;
  #[global] exam_mapG :: ghost_mapG Σ nat nat;
}.

Definition examΣ : GRA := ##[mono_listΣ nat; ghost_mapΣ nat nat].

Global Instance subG_examG {Σ} : subG examΣ Σ -> examG Σ.
Proof.
  intros Hsub. unfold examΣ in Hsub.
  destruct (subG_inv _ _ _ Hsub) as [Hlist Hmap].
  constructor.
  - by apply subG_mono_listΣ.
  - by apply subG_ghost_mapΣ.
Qed.

(* The supplied assumptions have a concrete, finite resource model. *)
Lemma examΣ_supported : examG examΣ.
Proof. apply subG_examG. apply _. Qed.
