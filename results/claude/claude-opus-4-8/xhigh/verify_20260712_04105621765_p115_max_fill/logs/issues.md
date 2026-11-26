# Issues — p115_max_fill (verify_20260712_04105621765_p115_max_fill)

## Case summary

`max_fill(grid, grid_rows, grid_cols, capacity)` computes, for each 0/1 row, the
number of bucket trips `ceil(rowSum/capacity)` and sums them.
- Contract (fixed): `Ensure problem_115_spec_z(rows, capacity, __return)` where
  `problem_115_spec_z rows cap ret := Z.to_nat ret = required_trips_impl (nat_grid_of_z rows) (Z.to_nat cap)`
  (a **nat**-level fold in the read-only deps `p115_max_fill.v`).
- The natural loop-level facts are the **Z**-level deps helpers
  `trips_prefix_z`, `row_sum_prefix_z`, `row_trip_z`, `sum_z`.
- Structural sibling used only as an annotation/spatial template:
  `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c` +
  `SeparationLogic/examples/QCP_demos_LLM/two_d_int_ptr_array_proof_manual.v`
  (that demo only proves a range property `out <= i*grid_cols`, NOT functional correctness).

## Annotation design (predicate-first)

Kept the demo's memory-shape invariants (open row via `IntPtrArray2::missing_i` +
`data_at` + `IntArray::full`, then re-merge) and its range invariants
`0<=out<=i*grid_cols`, `0<=sum<=j` (needed for `int` overflow safety), and ADDED the
functional invariants:
- outer loop: `out == trips_prefix_z(rows, i, capacity@pre)`
- inner loop: `sum == row_sum_prefix_z(Znth(i,rows,nil), j)`
- post-inner `Assert`: `sum == row_sum_prefix_z(Znth(i,rows,nil), grid_cols@pre)`
`sum_z` is NOT in the C's `Extern Coq` list, so the full row sum is expressed as
`row_sum_prefix_z(row, grid_cols)` and bridged to `sum_z row` in the proof.

## Issues hit and resolutions

1. **nat↔Z spec bridge (the real manual burden).** The `Ensure` is a nat fold; the loop
   maintains a Z fold. Return VC needs
   `Z.to_nat (trips_prefix_z rows (Zlength rows) cap) = required_trips_impl (nat_grid_of_z rows) (Z.to_nat cap)`.
   Proved by an inline list-induction fold-homomorphism (`Hgen`) whose per-row step is
   `Z.to_nat (row_trip_z row cap) = (count_water (nat_row_of_z row) + cn - 1)/cn` (nat div),
   which itself needs `count_water (nat_row_of_z row) = Z.to_nat (sum_z row)` for nonneg rows.
   Toolkit: `Z2Nat.inj_add`, `Z.quot_div_nonneg`+`Z2Nat.inj_div`, `Z2Nat.inj_sub`,
   `Nat.div_add`, `Nat.div_small`, `Nat2Z.inj_add`, `Z2Nat.id`.
2. **No helper lemmas allowed in proof_manual** (final-check §5). All helpers
   (`firstn_S_snoc`, `sum_z_app`, row-sum step, `AllF` index→`Forall`, `count_water`
   accumulator, `row_trip` eval/nonneg, per-row `trip_to_nat`, fold bridge `Hgen`) are
   inlined as `assert (H : forall ...) by (induction ...)` inside each witness proof.
   Developed/validated first in a throwaway `.tmp/probe.v`, then inlined.
3. **`unfold Znth` over-unfolds the array argument.** In `entail_wit_4`, `unfold Znth`
   turned `Znth i rows nil` (the row) into `nth (Z.to_nat i) rows nil`, so the
   `firstn_S_snoc` rewrite target no longer matched. Fix: prove the row-sum step as a
   generic lemma over an abstract `row`, then instantiate at `Znth i rows nil`.
4. **`string_scope` steals `=?`.** proof_manual opens `string_scope` (header), so a bare
   `sum =? 0` parses as `String.eqb` ("term sum has type Z, expected string"). Fix:
   force `(sum =? 0)%Z` / `(s =? 0)%Z` on every explicit `Z.eqb` destruct.
5. **Return VC still an SL entailment after `pre_process_default`.** Goal was
   `full |-- “spec” && full`; my Prop-level rewrites/`reflexivity` can't close an SL goal.
   Fix: `entailer!` first (cancels `full`, leaves the pure `problem_115_spec_z ...`), then
   run the inline bridge.
6. **nil vs `__default__List_Z` default.** Range/cell obligations use PreH cell bound
   stated with `Znth _ rows __default__List_Z`, goals use `Znth _ rows nil`. Bridged with
   `Znth_indep` (in-bounds index). The `entail_wit_5` merge is instantiated with
   `Znth i rows nil` (not `__default__List_Z`) so the functional `sum` conjunct keeps
   matching `PreH` after `subst j`.

## Spatial / safety witnesses

`safety_wit_6/8/9` (int overflow of `sum+=`, `out+=`, `(sum-1)/capacity`) and
`entail_wit_2` (open row) / `entail_wit_5` (re-merge row) reuse the demo's proven tactics
(`full_split_to_missing_i`, `missing_i_merge_to_full`, `Z.quot_le_upper_bound`, `Znth_indep`).

## Forbidden-lemma scan

grep of all 23 forbidden lemma names against `p115_max_fill_proof_manual.v`: **no hits**.

## Final compile (dependency order, from SeparationLogic/)

deps `p115_max_fill.v` → `p115_max_fill_goal.v` → `p115_max_fill_proof_auto.v` →
`p115_max_fill_proof_manual.v` → `p115_max_fill_goal_check.v` : all `EXIT 0`.
No `Admitted` / `admit` / extra `Axiom` in proof_manual.
