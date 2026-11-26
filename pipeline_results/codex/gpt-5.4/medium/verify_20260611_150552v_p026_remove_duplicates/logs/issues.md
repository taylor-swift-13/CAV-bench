## Issues

1. `symexec` initially failed in `contains` with `Lack of assertions in some paths for the loop` at line 51.
   Resolution: added a prefix-semantics loop invariant using `contains_spec(x, sublist(0, i, l), 0)`.

2. `symexec` then failed on the loops in `p026_remove_duplicates` because they had no verification assertions.
   Resolution: added loop invariants for
   - zero-initialization of `has1` / `has2`
   - semantic tracking of `has1` / `has2` during duplicate classification
   - output-size counting
   - output array construction

3. `goal_check.v` failed because `proof_manual.v` was empty and `proof_auto.v` did not provide all witnesses.
   Resolution: proved the missing witnesses in `p026_remove_duplicates_proof_manual.v`:
   - `proof_of_contains_entail_wit_1`
   - `proof_of_contains_entail_wit_2`
   - `proof_of_contains_return_wit_1`
   - `proof_of_contains_return_wit_2`
   - `proof_of_p026_remove_duplicates_entail_wit_1`
   - `proof_of_p026_remove_duplicates_entail_wit_2`
   - `proof_of_p026_remove_duplicates_entail_wit_3`

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

Final Result: Success
