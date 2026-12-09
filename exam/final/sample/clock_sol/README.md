# Clock exercise

The nine Rocq files follow the stack exercise's structure. The clock uses a
module-local natural number initialized to zero; there is no memory module,
scheduler, or yield.

- `ClockI.v` supplies the implementation: `tick` increments the local state
  using `cgetU` and `cput`; `now` returns it.
- `ClockRes.v` supplies the public `clock_resources` record. Define the
  concrete predicates, prove their laws, and prove allocation. The record
  construction is provided.
- `ClockA.v` asks for the specifications of `tick` and `now` using direct
  resource events, without function specifications.
- `ClockIA.v` asks you to define `Ist`, then prove simulations of both
  operations and contextual refinement from `ClockI.t` to `ClockA.t R`.
- `ClientI.v` supplies `old = now(); tick(); new = now()`, followed by the
  check `old <= new`. `ClientA.v` simply returns unit.
- `ClientIA.v` asks you to define its `Ist`, then prove contextual refinement
  from `ClientI.t ★ ClockA.t R` to `ClientA.t`.

`Time R old` is persistent knowledge that the clock has reached `old`.
`TimeAuth R cur` is authoritative ownership of the current time.
The record explicitly includes the persistence proof for `Time` and the laws
for checking snapshots, producing snapshots, and advancing authority.

The implementation section assumes the supplied `examG Σ` resource
environment from `../lib/ExamRes.v`. Both resource libraries are available;
the context does not prescribe which one to use. Keep this context and the
public theorem signatures unchanged: do not add hypotheses or assume resource
laws. The environment contains only concrete resource-algebra inclusions,
and `examΣ_supported` proves it has a finite resource model. You must prove
the allocation lemma using that environment, as well as the predicate laws.

The `now` specification follows the slide:

```text
old <- Take nat;
Assume (Time R old);
cur <- Choose nat;
Guarantee (Time R cur * pure (old <= cur));
return cur
```

The initial clock condition is `TimeAuth R 0`. The client needs `Time R 0`
for its first call to `now`. `clock_resources_alloc` must supply both under
`o=>`, using a single allocated resource instance.

The specifications and generic simulations use only the public record, so
those exercises can be completed while the concrete resource exercise remains
admitted. The public record and its persistence instance are supplied; both
simulation invariants are exercises.

With Rocq/opam active and CRIS dependencies already built, run from the
repository root:

```sh
make -C exam/final/sample/clock
make -C exam/final/sample/clock_sol
```

Both Makefiles build the shared resource libraries in `../lib` first. Each
version has its own `_CoqProject` and uses the logical namespace
`CRIS.exam_clock`; imports resolve locally within that version.

## Solution representation

The solution follows the slide's history representation:

```text
Time γ t     := exists history, γ ↪◯ML history * pure (last history = Some t)
TimeAuth γ t := exists history, γ ↪●ML history *
                 pure (Sorted Nat.le history /\ last history = Some t)
```

The history contains natural numbers. Its last element is the current time;
the sortedness of the authoritative history ensures that the last element of
any snapshot prefix is no larger than the current time. Allocation starts
with `[0]`, and a tick appends `S t`. The supplied `clock_instance` record
packages these predicates and their proved laws.

The solution has no admissions or new axioms. As with the stack example,
contextual refinement inherits the existing CRIS/Rocq assumptions, including
itree extensionality `bisim_is_eq`.
