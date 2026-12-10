# Sequential linked-list stack sample

`stack/` contains the exercise; `stack_sol/` contains the completed solution.
Each directory contains the same nine Rocq files and its own build configuration.

## Representation and exercises

The stack handle `head : StackHdr.loc` is the address of an allocated, mutable
head cell. Its contents are either null or a pointer to the first list node.
Each node contains an integer (encoded directly as `Vint v`) and the
next pointer. Operations are sequential and contain no scheduler or yield.
`pop` unlinks the first node; reclamation is outside this exercise.

```text
head --> [p]       p --> [value; next] --> ... --> null
```

`StackRes.v` separates two predicates:

- `Nodes p st` describes the list starting at pointer value `p`.
  The record provides construction at null, inversion of the empty case,
  and folding/unfolding of a cons cell.
- `Stack R head st` owns the head cell and the list described by record `R`:
  `∃ p, head ↦ p ∗ Nodes R p st`.

Consequently, the empty-stack construction law is
`head ↦ Vnullptr ⊢ Stack R head []`. An allocated head cell is still needed
for an empty stack. The recursive predicate's base case is
`Nodes p [] := ⌜p = Vnullptr⌝`. In the solution, `linked_nodes` is a `Fixpoint`
on the abstract list and `linked_resources` instantiates the record.

Fill the holes in this order:

1. `StackRes.v`: define the list predicate and prove its laws. Replace the
   `linked_nodes` placeholder with a `Fixpoint`. The record construction
   `linked_resources`, the generic `Stack` definition, and the proofs of
   `stack_unfold` and `stack_empty` are supplied in both versions.
2. `StackA.v`: define `new`, `push`, and `pop` using direct `Assume` and
   `Guarantee` events over resources. `new` returns the chosen handle.
3. `StackIA.v`: prove each operation's simulation and contextual refinement
   from `StackI.t ★ MemA.t ∅` to `StackA.t R`.
4. `ClientIA.v`: prove the client's simulation and contextual refinement
   from `ClientI.t ★ StackA.t R` to `ClientA.t`.

The stack specification and generic simulation proofs can be completed
independently of the list-resource exercise. The supplied `Stack` definition
and helper lemmas depend only on the abstract record `R`, so the generic
`StackIA.ctxr` theorem need not depend on any admitted resource exercise.
Neither simulation proof unfolds `linked_nodes` or `linked_resources`.
Both files also specialize the contextual refinement theorem to the concrete
resource instance; these `ctxr_linked` specializations depend on completing
the list-resource exercise.

The supplied client takes a natural number `n` and repeats the following
`n` times: allocate a stack, read an integer through `input`, push and pop it,
and emit the popped value through `output`. Its specification reads and emits
an integer `n` times directly. Both `main` functions are structural fixpoints
over `n`, with no calls or I/O at zero. The client simulation uses induction
on `n`. Both abstract modules have
initial condition `emp`. All sample function declarations use `None` for
the function specification; no function-specification development is required.
The stack proof uses the existing memory abstraction and `MemTactics` from
`CRIS-examples`.

## Building

Initialize and build CRIS dependencies as described in the repository's main
README. With the Rocq/opam environment active, run these from the repository root:

```sh
make -C CRIS-examples sequential/imp_system/mem/MemTactics.vo
make -C exam/final/sample/stack_sol
make -C exam/final/sample/stack
```

The two directories deliberately use the same logical namespace,
`CRIS.exam_stack`, so an exercise solution can be copied between them.
Open each directory with its own `_CoqProject`; each build resolves the sample
imports locally and does not import the other directory.
The template compiles with its intentional `Admitted` holes. The solution
contains no admissions or new axioms.

## Validation and inherited assumptions

The solution was checked interactively with coqtail-mcp and compiled to `.vo`
files. `Print Assumptions` on both concrete `ctxr_linked` theorems reports the
existing framework/library assumptions: `classic`, `proof_irrelevance`,
`functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`constructive_definite_description`, and itree extensionality `bisim_is_eq`.
There are no sample-local axioms or admitted solution lemmas.
