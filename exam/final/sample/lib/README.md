# CRIS resource libraries

These are semantic ports of the supplied Iris `mono_list` and `ghost_map`
libraries. They use CRIS `iProp`, `own`, `inG`, and discrete `GRA` collections.
No syntactic predicates, `GTerm.t` definitions, or invariant rules are added.

Build from the repository root, with the Rocq/opam environment active and
CRIS dependencies already compiled:

```sh
make -C exam/final/sample/lib
```

Add this load path to a client's `_CoqProject`, adjusting the filesystem path
relative to that project:

```text
-Q /path/to/sf202602/exam/final/sample/lib CRIS.exam_lib
```

Then import:

```coq
From CRIS.common Require Import CRIS.
From CRIS.exam_lib Require Import mono_list ghost_map.
```

The resource collections are `mono_listΣ A` and `ghost_mapΣ K V`.
For semantic proofs, assume `mono_listG A Σ` and `ghost_mapG Σ K V`.
The classes can also be constructed with `solve_inG` from the corresponding
`subG` inclusion. Existing fraction, lower-bound, index, and map-element
notations remain available.

When classes are assumed on the CRIS heap algebra `Γ`, the supplied
`subHG_mono_list` and `subHG_ghost_map` instances transport them to `Σ`.
If inference cannot determine `Γ`, select it explicitly:

```coq
Context `{!crisG Γ Σ α β τ _S _I}.
Context `{!mono_listG Z Γ, !ghost_mapG Γ nat Z}.
Local Instance ml_sem : mono_listG Z Σ := subHG_mono_list (Γ:=Γ) _ _.
Local Instance gm_sem : ghost_mapG Σ nat Z := subHG_ghost_map (Γ:=Γ) _ _.
```

`mono_list_own_alloc`, `ghost_map_alloc`, and `ghost_map_alloc_empty` use
`o=>`, CRIS's allocation modality. Updates to already allocated resources
continue to use the ordinary basic update, `==∗`. The two modalities compose
using `iMod` when proving a conclusion under `o=>`.

All public bulk-map insertion, persistent insertion, lookup, deletion, and
replacement rules are retained, including empty maps. Deletion and replacement
handle empty maps separately because CRIS does not provide Iris's `own_unit`
rule at an arbitrary ghost name.

Six upstream rules are deliberately omitted, matching limitations of the
existing CRIS resource interface:

- `mono_list_lb_own_nil`: creates ownership at an arbitrary, possibly
  unallocated name. Instead, obtain an empty lower bound from allocated
  authority with `mono_list_lb_own_get`.
- `ghost_map_alloc_strong` and `ghost_map_alloc_strong_empty`: constrain the
  fresh name by an arbitrary infinite predicate, which CRIS allocation
  does not support. Use ordinary allocation instead.
- `mono_list_auth_own_unpersist`, `ghost_map_elem_unpersist`, and
  `ghost_map_auth_unpersist`: require Iris's nondeterministic `own_updateP`,
  which this CRIS interface does not expose. The forward persistence updates
  are retained.

The libraries contain no admissions or new axioms. They were checked with
coqtail-mcp and compiled, together with a separate client proof exercising
allocation, list append, map insertion/replacement, and bulk deletion and
replacement on empty and nonempty maps.

## Supplied exam resource environment

`ExamRes.v` supplies a shared `examG Σ` class with both resource libraries
available for natural-number data. The backing `examΣ` is the finite
composition of `mono_listΣ nat` and `ghost_mapΣ nat nat`.
`subG_examG` derives the class from an inclusion of that resource collection,
and `examΣ_supported` constructs the class for the concrete collection itself.
The class contains resource inclusions, not assumed application-specific laws.

An exercise can assume `examG Σ` without naming the resource library students
should choose. Keep that supplied context fixed and require students to prove
allocation and all application-specific resource laws; do not allow additional
logical hypotheses. The environment is supplied code, not an exercise.
