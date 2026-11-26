# Issues

## 1. Missing loop invariant causing symexec failure
- **Symptom**: symexec crashed with "Lack of assertions in some paths for the loop!"
- **Root cause**: The for-loop had no loop invariant annotation.
- **Fix**: Added `/*@ Inv Assert ... */` before the for-loop, specifying the loop invariant including index bounds, sum accumulator relationship (`sum == sum_upper_upto(i, l)`), list properties (`Zlength(l) == len`, `digit_sum_int_range`, `ascii_range`), and memory resource (`CharArray::full`).

## 2. Stale compiled artifacts from other mirrors causing coqc duplicate library error
- **Symptom**: `coqc` failed with "Required library string_bridge matches several files in path" across different case mirrors.
- **Root cause**: A previously-running case's `deps/` directory contained compiled `.vo`/`.vos`/`.vok` files for `string_bridge`, which Coq detected via the `-R examples SimpleC.EE` mapping.
- **Fix**: Removed stale compiled artifacts from other mirror's `deps/` directory. This is a build-environment cleanup issue that should be handled by runner's workspace management.

## 3. safety_wit_5 missing from proof_auto (manual obligation)
- **Symptom**: `goal_check.v` reported `proof_of_p066_digitSum_safety_wit_5 is missing`.
- **Root cause**: symexec assigned `safety_wit_5` (integer overflow safety check for uppercase addition) as a manual proof obligation.
- **Fix**: Proved `safety_wit_5` using the `digit_sum_int_range` spec which guarantees the sum stays within INT bounds.

## 4. Loop invariant required `Zlength(l) == len` for digit_sum_int_range application
- **Symptom**: The `digit_sum_int_range` spec requires `i < Zlength l` but the VC only had `i < len`.
- **Root cause**: The loop invariant didn't preserve the `Zlength(l) == len` fact from the function precondition.
- **Fix**: Added `Zlength(l) == len` to the loop invariant.

## 5. proof_manual.v lemma proof patterns
- **Proved lemmas**:
  - `proof_of_p066_digitSum_safety_wit_5`: integer overflow safety via `digit_sum_int_range`
  - `proof_of_p066_digitSum_entail_wit_1`: loop invariant initialization (i=0, sum=0)
  - `proof_of_p066_digitSum_entail_wit_2_1`: loop invariant preservation (uppercase branch)
  - `proof_of_p066_digitSum_entail_wit_2_2`: loop invariant preservation (non-uppercase/no-op branch)
  - `proof_of_p066_digitSum_entail_wit_2_3`: loop invariant preservation (impossible branch: char > 90 but >= 65)
  - `proof_of_p066_digitSum_return_wit_1`: final result matches `problem_66_spec`
- **Helper lemmas**: `firstn_S_split`, `sum_upper_list_app`, `sum_upper_upto_succ`, `firstn_all_Zlength`, `is_upper_true_iff`, `is_upper_false_lt`, `is_upper_false_gt`, `Znth_app_lt`
