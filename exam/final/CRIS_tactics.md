# CRIS tactic cheat sheet

In `ISim.sim_fun open MA MI Ist f`, **S** steps the source (`MA`, the specification, upper tree) and **T** steps the target (`MI`, the implementation, lower tree). Quoted names such as `"IST"` refer to Iris hypotheses.

## Starting a simulation

| Goal | What to type | What you get |
| --- | --- | --- |
| Module simulation (`ISim.t`) | `cStartModSim.` | Use the initial resources and states (`"SRC"`, `"TGT"`) to establish `Ist`, then apply one lemma per source function, e.g. `iApply simF_tick.` |
| Function simulation (`ISim.sim_fun`) | `cStartFunSim. unfold ClockI.now, ClockA.now.` | Both bodies run on the same `arg`. You have the state invariant as `"IST"`. |

## Stepping one side

`cStepsS.` and `cStepsT.` run consecutive automatic steps on one side, including silent (`Tau`) steps. For a module-local read or write, expose the matching `↦src` or `↦tgt` hypothesis. Below, `K` is the remaining simulation goal.

| Next event | Source | Target |
| --- | --- | --- |
| `Take X` | `cStepsS.` introduces an arbitrary value of type `X`. | `cForceT x.` supplies `x`. |
| `Choose X` | `cForceS x.` supplies `x`. | `cStepsT.` introduces an arbitrary value of type `X`. |
| `Assume P` | `cStepsS.` gives you `P` as `"ASM"`. | `cForceT.` leaves `P ∗ K`. |
| `Guarantee P` | `cForceS.` leaves `P ∗ K`. | `cStepsT.` gives you `P` as `"GRT"`. |

The clock client has a persistent snapshot `"OLD"` of time `old` when it calls `now` a second time. [Clock client proof](sample/clock_sol/ClientIA.v)

```coq
cInlineT. unfold ClockA.now. cStepsT.
cForceT old. cForceT. iSplitR; first done.  (* Take old, then supply its snapshot *)
cStepsT. rename _q into new.                (* Choose introduces the clock's reply *)
iDestruct "GRT" as "[#NEW %Hle]".           (* snapshot at new and Hle : old <= new *)
```

- On the source, `cForceS (b, 0%Z). cForceS. iSplitL "HEAD".` chooses the allocated address and sets aside `"HEAD"` to prove the guarantee. [Stack allocator proof](sample/stack_sol/StackIA.v)
- `cForcesS.` repeats source forcing. The cell proof uses `cForcesS. iFrame. cStepsS.` to supply the guaranteed resource and resume. [Cell proof](../../lectures/examples/Cell/CellProof.v)
- If stepping stops at `Any.downcast` for a unit argument, the clock proof uses `destruct Any.downcast as [[]|]; cStepsT; cStepsS; try done.` [Clock proof](sample/clock_sol/ClockIA.v)

## Calls, I/O, and returns

| Next operation | What to type | Effect |
| --- | --- | --- |
| A call with a known body | `cInlineS.` or `cInlineT.` | Replace the call with its body on that side. |
| Same `Call f arg` on both sides | `cCall "IST" as (r1) "IST".` | The first `"IST"` supplies the invariant. Continue with the shared result `r1` and the returned invariant named `"IST"`. |
| Same I/O operation and argument on both sides | `cStep.` | Both continuations receive the same reply, e.g. the integer read by `input`. |
| Both sides are at `Ret` | `cStep. iSplit; first done.` | Split the return goal `⌜rs = rt⌝ ∗ Ist`. A reflexive equality closes immediately, leaving `Ist` to restore. |

For a loop, `cCoind CIH g Hg with n.` records the simulation goal for arbitrary `n`. When both sides have made progress and the loop goal recurs, `cByCoind CIH.` applies that hypothesis. [CRIS lecture reading, §5.1](../../lectures/cris.pdf#page=17)

## Target memory calls

```coq
From CRIS.imp_system.mem Require Import MemTactics.
```

Use `cStepsT.` to reach the target call. If the cell is inside a larger assertion, expose it with `iDestruct` so the tactic can find it by address. [MemTactics.v](../../CRIS-examples/sequential/imp_system/mem/MemTactics.v)

| Target call | What to type | Result |
| --- | --- | --- |
| `MemHdr.alloc` for `n` cells | `mAllocT as (b) "NODE".` | Returns `Vptr (b, 0%Z)`. `"NODE"` owns all `n` cells, each holding `Vundef`. |
| `MemHdr.load` at `l` | `mLoad.` | Reads `v` and preserves `l ↦{q} v`. Fractional ownership suffices. |
| `MemHdr.store` of `v` at `l` | `mStore.` | Updates full ownership `l ↦ old` to `l ↦ v` under the same name. Returns `Vint 0`. |

In stack `push`, `"HEAD"` contains `p` and each new node has two cells. [Stack push proof](sample/stack_sol/StackIA.v)

```coq
mLoad.                               (* reads p from "HEAD" *)
mAllocT as (b) "NODE". simpl.
iDestruct "NODE" as "[VALUE [NEXT _]]".
mStore.                              (* "VALUE" now owns (b, 0) ↦ Vint v *)
mStore.                              (* "NEXT"  now owns (b, 1) ↦ p *)
mStore.                              (* "HEAD" now points to the new node *)
```

## Module definitions and linking

| Goal in the lectures | Example |
| --- | --- |
| Discharge scope and function-map obligations after a module definition | `Solve All Obligations with mod_tac.` |
| Prove a concrete list of scopes has no duplicates | `prove_nodup.` |
| Build a resource instance from `subG cellΓ Γ` | `solve_inG.` |
| Expose a function specification's precondition or postcondition | `unfoldPrePost.` |
| Name the components of a linked module | `jIntros (ctx_refines_BiProset) "(MAIN & CTX)".` |
| Apply a refinement lemma to one component | `jPoseProof SFilter.smod_filter_intro with "CTX" as "CTX".` |
| Frame matching module components from the context | `jFrame.` |
