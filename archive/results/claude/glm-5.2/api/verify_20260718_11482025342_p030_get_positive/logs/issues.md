# issues.md — p030_get_positive (CAV verify)

## Case
- Function `p030_get_positive(const int* l, int l_size)`: allocate an `IntArray`
  struct, filter the positive elements of `l` (preserving order) into a freshly
  malloc'd buffer of length `l_size`, store the count in `out->size`, return `out`.
- Contract (function-level `Require`/`Ensure`) preserved unchanged. The `Ensure`
  is a disjunction: malloc-fail case `(data==0 && size==0 && emp)` or success
  case giving `problem_30_spec_z(input, output)` =
  `output = filter_positive_30 input`.
- Deps `p030_get_positive.v` (read-only) defines `problem_30_pre_z`,
  `problem_30_spec_z`, `problem_30_prefix_z` (`= filter_positive_30 (firstn
  (Z.to_nat i) input)`), and `filter_positive_30`.

## Annotation work
- Added a single loop `Inv Assert` (verification annotation only; function
  contract untouched) tracking:
  - stability bridges `l == l@pre`, `l_size == l_size@pre`, `Zlength(input) == l_size@pre`;
  - bounds `0 <= i <= l_size@pre`, `0 <= output_size <= i`;
  - `out != 0`, `data != 0` (from malloc contracts);
  - `Zlength(output_so_far) == output_size`;
  - `problem_30_prefix_z(input, i, output_so_far)` (filtered prefix relation);
  - spatial: `data_at(out->data, data) * data_at(out->size, 0) *
    IntArray::seg(data, 0, output_size, output_so_far) *
    IntArray::undef_seg(data, output_size, l_size@pre) *
    IntArray::full(l, l_size@pre, input)`.
- `malloc_int_array` contract guarantees `__return != 0`, so the
  `if (out->data == 0)` early-return branch is dead (contradictory premises);
  symexec confirmed (`safety_wit_3` asks `|-- False`).
- symexec ran successfully with the canonical command and generated
  goal/proof_auto/proof_manual/goal_check.

## Manual proof obligations (proof_manual.v)
Four real obligations (the `_split_goal_*` are `Abort` diagnostics, left as-is):
1. `entail_wit_1` — loop init: witness `output_so_far := nil`;
   `undef_full_to_undef_seg` + `seg_empty` + cancels; pure:
   `problem_30_prefix_z input 0 nil` (filter_positive_30 [] = []) + bounds.
2. `entail_wit_2_1` — positive branch: witness
   `output_so_far_2 ++ [Znth i input 0]`; resources cancel; pure core is
   `problem_30_prefix_z input (i+1) (output_so_far_2 ++ [v])` with `v > 0`.
3. `entail_wit_2_2` — non-positive branch: witness `output_so_far_2`
   (unchanged); pure core is `problem_30_prefix_z input (i+1) output_so_far_2`
   with `v <= 0`.
4. `return_wit_1` — exit: `Right` (success disjunct), witnesses
   `output := output_so_far`, `size := output_size`, `data := data_2`;
   resources cancel; pure core is `problem_30_spec_z input output_so_far` =
   `output_so_far = filter_positive_30 input` via
   `firstn (Z.to_nat l_size_pre) input = input` (bridge + `sublist_self`,
   using `i = l_size_pre` and `Zlength input = l_size_pre`).

## Key proof lemmas (inline `assert`s, no top-level helpers)
- Bridge `firstn (Z.to_nat k) input = sublist 0 k input` (definitional:
  `sublist 0 k l = skipn 0 (firstn (Z.to_nat k) l)`).
- `sublist_split 0 (i+1) i input` + `sublist_single 0 i input` to extend the
  prefix by `[Znth i input 0]`.
- `filter_positive_30 (a ++ b) = filter_positive_30 a ++ filter_positive_30 b`
  (induction on `a`).
- `filter_positive_30 [v] = [v]` when `v > 0`; `= []` when `v <= 0`
  (`Z.ltb` case analysis).
- Reference examples read: `QCP_demos_LLM/array_cases.c` + its proof_manual
  (`array_copy1`, `array_concat`, `memset` seg/undef_seg patterns).

## Status
- annotation: done, symexec OK (freshness re-verified: a fresh symexec run on the
  current annotated C reproduces a byte-identical `goal.v`).
- proof_manual: DONE - all 4 manual obligations discharged with real `Qed` proofs
  (no `Admitted`, no extra `Axiom`, no top-level helper declarations, no forbidden
  lemmas).
- final-check sequence (clean rebuild, dependency order):
  deps -> goal -> proof_auto -> proof_manual -> goal_check : all compile.

## Debugging notes
- First compile failed on `entail_wit_2_1` because the inline
  `filter_positive_30_app` induction named the cons head generically (not `z`),
  so `destruct (Z.ltb 0 z)` could not find `z`. Fixed with
  `induction a as [| z a' IHa]` (validated via an isolated `.tmp/probe21.v`).
- `problem_30_prefix_z input 0 nil` (init) and
  `Zlength nil = 0` close by `reflexivity` (definitional), so the pure-side
  catch-all uses `first [lia | assumption | reflexivity]`.
- Bridge `firstn (Z.to_nat k) input = sublist 0 k input` holds by conversion
  (`sublist 0 k l = skipn 0 (firstn (Z.to_nat k) l)`), so `reflexivity` suffices.

Final Result: Success
