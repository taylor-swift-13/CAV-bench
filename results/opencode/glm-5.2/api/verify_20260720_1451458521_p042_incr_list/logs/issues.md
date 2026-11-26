# Issues Log — p042_incr_list

## Case
- Input: `p042_incr_list.c` (increment each element of an int array by 1, return via IntArray struct)
- Target function: `p042_incr_list`
- Proof type: direct proof

## Annotation
Added a single loop invariant tracking:
- `data_prefix == map_incr(sublist(0, i, input_l))` — first `i` elements of output are the incremented prefix of input
- `IntArray::seg(data, 0, i, data_prefix) * IntArray::undef_seg(data, i, l_size)` — output array split into written prefix and undefined suffix
- `IntArray::full(l, l_size, input_l)` — input array unchanged
- `data_at(&(out->data), data) * data_at(&(out->size), l_size)` — struct fields tracked
- Range facts: `0 <= i <= l_size`, `l_size < INT_MAX`, `list_incr_int_range(input_l)`

Pattern reference: `QCP_demos_LLM/array_cases.c` (memset / array_copy1 seg+undef_seg pattern).

## Symexec
Ran successfully on first attempt, generated 4 manual VCs:
1. `safety_wit_3` — overflow check for `l[i] + 1` (from `list_incr_int_range`)
2. `entail_wit_1` — loop init: `undef_full` → `seg_empty + undef_seg`
3. `entail_wit_2` — loop step: seg extension after `data[i] = l[i] + 1`
4. `return_wit_1` — loop exit: `seg + undef_seg_empty` → `full` + `problem_42_spec`

## Proof challenges and resolutions

### 1. Hypothesis naming for `list_incr_int_range`
After `dump_pre_spatial`, `list_incr_int_range input_l` was `H6` (not `H5`, which was `problem_42_pre input_l`). Fixed by using correct hypothesis number.

### 2. `problem_42_pre` simplification
`problem_42_pre input_l` (= `True`) is auto-simplified from goal pure facts by `split_pures`. Adjusted bullet counts accordingly — used `try lia; try assumption` for entail_wit_1, and explicit bullets for entail_wit_2.

### 3. Struct field resource cancellation
The `<anonymous struct>` field resources (`data_at(&(out->data), data)`, `data_at(&(out->size), l_size)`) needed explicit `cancel` with the `&(ptr # "<anonymous struct>" ->ₛ "field")` notation. Pattern learned from `array_to_list_entail_wit_1`.

### 4. `subst i` not propagating to spatial part
`subst i` didn't replace `i` in the spatial resources of `return_wit_1`. Fixed by using `rewrite Hi in *` instead (following `array_vector_sum_return_wit_1` pattern).

### 5. `nth_map` vs `map_nth` naming
The standard library lemma is `map_nth` (not `nth_map`). Discovered after `nth_map` was not found in the environment.

### 6. `nth_indep` type inference failure
`nth_indep` from `Coq.Lists.List` failed with a type error (`Z.to_nat j : nat` expected as `Z`). Root cause unclear (possible section variable discharge issue). Worked around by using `Znth_indep` from `ListLib.General.Length` (takes `Z` index directly), applied before `unfold Znth`.

### 7. `map_nth` unification with reduced default
`apply map_nth` failed because the goal had default `1` (reduced) while `map_nth` expects `f d` (unreduced). Fixed by using `change` to convert the goal to the unreduced form before `apply map_nth`.

## Final result
All 4 manual VCs proven with real proofs. `goal_check.v` compiles successfully. No `Admitted` or extra `Axiom` in `proof_manual.v`.
