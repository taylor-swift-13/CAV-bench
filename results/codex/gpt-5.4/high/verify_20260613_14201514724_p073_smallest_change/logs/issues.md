# Issues

- `symexec` initially failed with `Error: Lack of assertions in some paths for the loop!` at `verify_20260613_14201514724_p073_smallest_change.c:37`. Fixed by adding a loop `Inv Assert` that preserves the full array resource and tracks `out == count_half_mismatches_upto(i, lv)` together with `2 * i <= arr_size@pre`.
- After annotation repair, `goal_check.v` exposed missing manual witnesses: `p073_smallest_change_safety_wit_9`, `p073_smallest_change_entail_wit_1`, `p073_smallest_change_entail_wit_2_1`, `p073_smallest_change_entail_wit_2_2`, and `p073_smallest_change_return_wit_1`.
- The manual proof fixes were all local to `p073_smallest_change_proof_manual.v`: instantiating `smallest_change_int_range`, normalizing `count_half_mismatches_upto (i + 1)`, splitting the equal/unequal comparison branches, and proving the loop-exit index corresponds to `Zlength lv / 2`.
- Reference cases consulted during repair: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/array_cases.c`, and `tutorial/T3-assertion-and-invariant.md`.

Final Result: Success
