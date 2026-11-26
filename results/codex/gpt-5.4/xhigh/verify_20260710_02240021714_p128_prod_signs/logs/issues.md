## Issues

1. Initial symexec failed with `Error: Lack of assertions in some paths for the loop!` at the `for` loop in `verify_20260710_02240021714_p128_prod_signs.c`.
Resolution: added a predicate-first loop invariant over `prod_signs_prefix`, plus loop-body `Assert` blocks that connect `current`, `mag`, and the next prefix state.

2. After adding loop assertions, symexec failed with `Fail to Remove Memory Permission of mag`.
Resolution: kept loop-scope locals `current` and `mag` in the final loop-body full assertion so QCP could reclaim their local stores at block exit.

3. Generated manual VCs were left in an empty `p128_prod_signs_proof_manual.v`.
Resolution: completed the required witness proofs in `p128_prod_signs_proof_manual.v`, including:
   - `abs_return_wit_1`, `abs_return_wit_2`
   - `p128_prod_signs_safety_wit_7`, `p128_prod_signs_safety_wit_15`
   - `p128_prod_signs_entail_wit_1`, `p128_prod_signs_entail_wit_3`
   - `p128_prod_signs_entail_wit_4_1`, `p128_prod_signs_entail_wit_4_2`, `p128_prod_signs_entail_wit_4_3`
   - `p128_prod_signs_return_wit_1`, `p128_prod_signs_return_wit_2`
   - `p128_prod_signs_partial_solve_wit_2_pure`

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Final Check Notes

- Symexec rerun succeeded on the final annotated C.
- Sequential `coqc` succeeded for `deps/p128_prod_signs.v`, `p128_prod_signs_goal.v`, `p128_prod_signs_proof_auto.v`, `p128_prod_signs_proof_manual.v`, and `p128_prod_signs_goal_check.v`.
- `rg` found no `Admitted.` or extra `Axiom` in `p128_prod_signs_proof_manual.v`.
