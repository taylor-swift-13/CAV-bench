## Issue 1: symexec failed on missing loop invariant

- Symptom: `linux-binary/symexec` failed with `Lack of assertions in some paths for the loop!` in `verify_20260615_1458386030_p052_below_threshold.c`.
- Cause: the `for` loop had no invariant, so QCP could not carry the prefix property needed for the early-return path and the normal exit path.
- Fix: added a predicate-first invariant stating `0 <= i <= l_size`, preserved array ownership, and `forall j, 0 <= j < i -> input_l[j] < t`.

## Issue 2: manual witness obligations remained after symexec

- Symptom: `goal_check` first reported missing `proof_of_p052_below_threshold_entail_wit_2`, then `proof_of_p052_below_threshold_return_wit_1`.
- Cause: `proof_auto.v` discharged only auto-solvable witnesses; the prefix-extension entailment and the two return semantics witnesses needed manual proofs.
- Fix: added three lemmas in `p052_below_threshold_proof_manual.v`:
  - `proof_of_p052_below_threshold_entail_wit_2`
  - `proof_of_p052_below_threshold_return_wit_1`
  - `proof_of_p052_below_threshold_return_wit_2`

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `tutorial/T3-assertion-and-invariant.md`

Final Result: Success
