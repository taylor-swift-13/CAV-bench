# Issues Log — verify_20260711_1644029033_p003_below_zero

Target function: `p003_below_zero` (HumanEval "below_zero": scan running prefix sums,
return 1 as soon as a prefix sum goes strictly negative, else return 0).

## Contract (unchanged, staged by runner)

- `Require`: `0 <= operations_size < INT_MAX`, every prefix sum `sum(sublist(0,k+1,l))`
  (0 <= k < size) lies in `[INT_MIN, INT_MAX]`, and `IntArray::full(operations, size, l)`.
- `Ensure`: `( (ret<>0 /\ exists k, prefix_sum k < 0) \/ (ret=0 /\ forall k, prefix_sum k >= 0) )
  && IntArray::full(...)`.

`sum` (AUXLib.ListLib `fold_right Z.add 0`) and `sublist` (ListLib positional) are builtin
predicates declared in `int_array_def.h`; no external predicate definition was needed, and
the staged `deps/p003_below_zero.v` definitions (`zsum_3`, `problem_3_spec`) are not referenced
by the contract, so no `Import Coq` directive was added.

## Annotation work

Only a single `/*@ Inv Assert ... */` loop invariant was added (no change to Require/Ensure or
the executable body). Invariant carries:
- `@pre` bridges + `0 <= i <= operations_size`;
- running-sum equation `num == sum(sublist(0, i, l))`;
- hidden property "every prefix sum seen so far is >= 0": `forall k, 0<=k<i -> 0<=sum(sublist(0,k+1,l))`;
- the Require prefix-sum range constraint (re-carried so the per-iteration `num += operations[i]`
  addition-safety VC is dischargeable);
- `IntArray::full(operations, operations_size, l)`.

Reference examples read: `QCP_examples/QCP_demos_LLM/sum.c` +
`SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` (running-sum `sum(sublist(0,i,l))`
invariant and the `sublist_split`/`sum_app`/`sublist_single` proof idiom);
`QCP_examples/QCP_demos_LLM/swap.c` + `swap_proof_manual.v` (disjunctive postcondition via
`Left`/`Right`/`Exists`).

## Symexec

`symexec ... --no-exec-info` succeeded first try; generated 5 manual obligations:
`safety_wit_3`, `entail_wit_1`, `entail_wit_2`, `return_wit_1`, `return_wit_2`
(other safety/partial_solve witnesses discharged by proof_auto).

## Manual proofs (proof_manual.v) — issues encountered

1. **`entail_wit_1` (loop entry).** Initial attempt with an explicit
   `split_pure_spatial`/`split_pures` block failed with `Error: No such goal` at line 49 —
   `pre_process` alone already closes this witness (same as the reference `arr_sum_for_entail_wit_1`),
   including `0 = sum(sublist 0 0 l)`. Fix: proof body reduced to `pre_process.`.

2. **Running-sum step lemma.** All non-trivial witnesses need
   `sum(sublist 0 (i+1) l) = sum(sublist 0 i l) + Znth i l 0`. Proved inline via
   `sublist_split 0 (i+1) i l` -> `sum_app` -> `sublist_single 0 i l` -> `simpl; lia`.
   Side conditions (`i+1 <= Zlength l`, `i < Zlength l`) discharged by `lia` after
   `prop_apply IntArray.full_Zlength; Intros_p Hlen`. Confirmed `sublist_single`'s first
   argument is the default element `d` (section `Context {A}(d:A)` in listlib/General/Length.v),
   so `sublist_single 0 i l : sublist i (i+1) l = [Znth i l 0]`.

3. **Hypothesis-name robustness.** To avoid depending on `pre_process`'s H-numbering, the two
   universally-quantified precondition facts are selected with `match goal with H : forall k:Z,
   _ -> INT_MIN <= _ /\ _ <= INT_MAX |- _ => ...` (range forall) and `... -> 0 <= sum _ ...`
   (nonneg forall). These patterns disambiguate cleanly.

4. **Disjunctive returns.** `return_wit_1` (ret=0) -> `Left`, then the loop's nonneg forall gives
   `forall k<size, prefix_sum>=0` (i=size at exit). `return_wit_2` (ret=1) -> `Right; Exists i`,
   witness `k=i`, with `sum(sublist 0 (i+1) l) < 0` from `num+Znth i l 0 < 0` + step lemma.

No annotation gap was exposed by proving; no `contract_program_mismatch_blocker`.

## Final compile (clean, dependency-ordered)

deps -> goal -> proof_auto -> proof_manual -> goal_check : all `coqc` EXIT=0.
Re-running symexec is non-destructive to proof_manual ("manual proof file not updated ...
file already exists").
