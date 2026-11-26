## Issues

- Symexec initially failed at the first `for` loop with `Lack of assertions in some paths for the loop!` on `verify_20260618_1819533100_p110_exchange.c:45`.
- Fix: added predicate-first loop invariants for both loops:
  - first loop tracks `num == count_even_upto(i, l1)`
  - second loop tracks `num == count_even_list(l1) + count_even_upto(i, l2)`
  - added a post-loop assertion `num == count_even_list(l1) + count_even_list(l2)`
- After symexec, `goal_check.v` failed because `p110_exchange_proof_manual.v` was empty and missing:
  - `proof_of_p110_exchange_entail_wit_1`
  - `proof_of_p110_exchange_entail_wit_2_1`
  - `proof_of_p110_exchange_entail_wit_2_2`
  - `proof_of_p110_exchange_entail_wit_3`
  - `proof_of_p110_exchange_entail_wit_4_1`
  - `proof_of_p110_exchange_entail_wit_4_2`
  - `proof_of_p110_exchange_entail_wit_5`
  - `proof_of_p110_exchange_return_wit_1`
  - `proof_of_p110_exchange_return_wit_2`
- Fix: proved all missing manual witnesses in `p110_exchange_proof_manual.v` using:
  - `sublist_split` and `sublist_single` to expose the newly processed element
  - direct reasoning on `even_zb`
  - `sublist_self` to close end-of-loop equalities
  - arithmetic on `problem_110_spec` for the two return cases

## Reference Cases Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

## Final Status

- symexec succeeded to file end
- deps compiled
- `p110_exchange_goal.v` compiled
- `p110_exchange_proof_auto.v` compiled
- `p110_exchange_proof_manual.v` compiled
- `p110_exchange_goal_check.v` compiled
- no `Admitted.` or extra `Axiom` in `p110_exchange_proof_manual.v`

Final Result: Success
