## Issues

- Baseline failure: `symexec` reported `Lack of assertions in some paths for the loop!` at the nested `for` loops in `verify_20260615_14003212525_p043_pairs_sum_to_zero.c`.
- Root cause: the case had no loop invariants for the outer scan over `i` and the inner scan over `j`.
- Fix:
  - Added an outer invariant using `scanned_i(input_l, l_size, i)` to express that all pairs with first index `< i` have already been ruled out.
  - Added an inner invariant using `scanned_j(input_l, l_size, i, j)` to express that, for the current `i`, all second indices `< j` have already been ruled out.
  - Added a body `Assert` before `if (l[i] + l[j] == 0)` to expose the array-read and arithmetic preconditions needed by symexec.
  - Kept the original contract and executable C unchanged.
- Proof failures after symexec:
  - `goal_check.v` first failed because `proof_of_p043_pairs_sum_to_zero_safety_wit_4` was missing.
  - After that, additional missing manual obligations were `entail_wit_1`, `entail_wit_4`, `entail_wit_5`, `return_wit_1`, and `return_wit_2`.
- Proof fixes:
  - `safety_wit_4`: discharged the integer-range VC directly from `pair_sum_int_range`.
  - `entail_wit_1`: used `IntArray.full_Zlength` to recover `Zlength(input_l) = l_size_pre`, then proved `scanned_i ... 0` vacuously.
  - `entail_wit_4`: extended `scanned_j` from `j` to `j + 1` using the branch fact `l[i] + l[j] <> 0`.
  - `entail_wit_5`: converted the concrete local store for `j` to wildcard store with `store_int_undef_store_int`, then lifted `scanned_j` to `scanned_i (i + 1)` after inner-loop exit.
  - `return_wit_1`: proved the `false` branch by contradiction from `scanned_i`, handling both `p < q` and `q < p`.
  - `return_wit_2`: proved the `true` branch by supplying the witnessed pair `(i, j)`.
- Official references read for this case:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/sortArray2.c`
  - `QCP_examples/LLM_bench/Algorithms/LongestIncreasingSubsequence/LongestIncreasingSubsequence.c`
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/common_strategy_proof.v`
- Final audit: `bash SeparationLogic/examples/CAV/verify_20260615_14003212525_p043_pairs_sum_to_zero/run_audit.sh` returned success.

Final Result: Success
