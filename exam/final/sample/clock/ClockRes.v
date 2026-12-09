From CRIS.common Require Import CRIS.
From CRIS.exam_lib Require Import ExamRes.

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

  (* Exercise: define the predicates using the supplied resource environment.
     Keep the context and theorem signatures unchanged; add no hypotheses. *)
  Definition time_own (γ : gname) (t : nat) : iProp Σ.
  Admitted.

  Definition time_auth_own (γ : gname) (t : nat) : iProp Σ.
  Admitted.

  Global Instance time_own_persistent γ t : Persistent (time_own γ t).
  Admitted.

  Lemma time_own_valid γ old cur :
    time_auth_own γ cur -∗ time_own γ old -∗ ⌜old <= cur⌝.
  Admitted.

  Lemma time_own_snapshot γ t :
    time_auth_own γ t ⊢ time_auth_own γ t ∗ time_own γ t.
  Admitted.

  Lemma time_auth_own_tick γ t :
    time_auth_own γ t ==∗ time_auth_own γ (S t).
  Admitted.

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
  Admitted.
End Implementation.
