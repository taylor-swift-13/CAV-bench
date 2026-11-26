# Issues Log — p136_largest_smallest_integers

## Case Overview
- **C file**: `QCP_examples/CAV/verify_20260722_06060113003_p136_largest_smallest_integers/verify_20260722_06060113003_p136_largest_smallest_integers.c`
- **Coq dir**: `SeparationLogic/examples/CAV/verify_20260722_06060113003_p136_largest_smallest_integers/`
- **Target function**: `p136_largest_smallest_integers`
- **Mode**: proof-only (annotation + symexec already done by prior agent)

## Issue 1: Undefined Ltac references `lns_nonneg` / `sps_nonpos`

**Phenomenon**: `proof_manual.v` had 8 calls to undefined Ltac tactics `lns_nonneg` (4×) and `sps_nonpos` (4×) in VCs `entail_wit_2_1`, `2_2`, `2_3`, `2_4`, `2_5`, `2_6`, `2_7`. The Ltac definitions had been removed by the prior agent but the call sites were not all updated.

**Root cause**: The prior agent's Python replacement script missed some occurrences.

**Fix**: Replaced each `{ lns_nonneg.` with:
```coq
{ rewrite Hext. unfold largest_negative_state in Hlns.
  destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
```
And each `{ sps_nonpos.` with:
```coq
{ rewrite Hext. unfold smallest_positive_state in Hsps.
  destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
```
This matches the pattern already used in VCs `2_3`, `2_4`, `2_6` where the inline code was correctly present. `left`/`right` work because `largest_negative_state`/`smallest_positive_state` are transparent definitions that unfold to disjunctions under `hnf`.

## Issue 2: `return_wit_1` spatial entailment — `entailer!` cannot construct `IntArray.full` from cells

**Phenomenon**: After canceling common spatial predicates (`IntArray.full lst_pre ...`, `retval->data`, `retval->size`), the remaining goal was:
```
(retval_2 + 1 * sizeof(INT)) |-> minpos ** (retval_2 + 0 * sizeof(INT)) |-> maxneg
|-- IntArray.full retval_2 2 (maxneg :: minpos :: nil)
```
`entailer!` could not solve this — `IntArray.full` is an opaque strategy-based assertion that `entailer!` cannot expand into individual cells.

**Investigation**: Tested `sep_apply` with `IntArray.seg_single`, `IntArray.seg_merge_to_seg`, `IntArray.seg_to_full` — `seg_single` worked for cell→seg conversion, but `seg_merge_to_seg` failed due to `**` operand ordering, and `logic_equiv_sepcon_comm` could not be applied via `sep_apply` (bi-entailment not supported by `sep_apply`).

**Fix**: `unfold IntArray.full` reveals the underlying `store_array` fixpoint. `cbn` then expands it to individual `|->` cells. After expansion, `entailer!` can match the cells (using `**` commutativity internally) and prove the pure side-conditions (`2 = 2`, `nil = nil`).

Final spatial block:
```coq
{ cancel (IntArray.full lst_pre lst_size_pre input_l).
  cancel ((&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2)).
  cancel ((&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 2)).
  unfold IntArray.full. cbn. entailer!. }
```

## Issue 3: `return_wit_1` pure part — `repeat split` over-decomposes `largest_smallest_prefix`

**Phenomenon**: `repeat split; try reflexivity` in the pure part of `return_wit_1` aggressively split `largest_smallest_prefix` into its conjuncts (`0 <= Zlength input_l <= Zlength input_l`, `largest_negative_state ...`, `smallest_positive_state ...`), so the first `{ }` block's `rewrite Hsub` failed with "Found no subterm matching `sublist 0 (Zlength input_l) input_l`".

**Fix**: Replaced `repeat split; try reflexivity` with targeted splits:
```coq
split; [reflexivity|]. split; [ | cbn; split ].
```
This produces exactly 3 subgoals matching the 3 `{ }` blocks:
1. `largest_smallest_prefix (Zlength input_l) input_l maxneg minpos`
2. `is_largest_negative input_l (neg_option_of_value maxneg)`
3. `is_smallest_positive input_l (pos_option_of_value minpos)`

## Issue 4: `assumption` failure in `return_wit_1` first pure subgoal

**Phenomenon**: After `rewrite Hsub` (rewriting `sublist 0 (Zlength input_l) input_l = input_l` in the goal only), `split; assumption` failed with "No such assumption" because `Ha` and `Hb` still contained `sublist 0 (Zlength input_l) input_l` while the goal had `input_l`.

**Fix**: Added `rewrite Hsub in Ha. rewrite Hsub in Hb.` before the goal rewrite:
```coq
rewrite Hsub in Ha. rewrite Hsub in Hb. rewrite Hsub.
split; [lia|]. split; assumption.
```

## Reference examples consulted
- `tutorial/T5-prove-vc.md` — `sep_apply`, `entailer!`, `Intros` tactic usage patterns
- `SeparationLogic/examples/QCP_demos_LLM/` — IntArray strategy goal files
- `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/` — `return_wit` proof pattern with `cancel.`
- `SeparationLogic/examples/LLM_bench/Algorithms/split_array_largest_sum/` — `return_wit` with `Exists` and `IntArray.full`

## Final state
- All 9 manual VCs (`entail_wit_1`, `entail_wit_2_1`–`2_7`, `return_wit_1`) proven with real proof work.
- No `Admitted`, no extra `Axiom`, no helper `Lemma`/`Definition` in `proof_manual.v`.
- `proof_manual.v` contains only 3 `Ltac` definitions + 9 witness theorem proofs.
- Full compile chain: deps → goal → proof_auto → proof_manual → goal_check — all pass.
