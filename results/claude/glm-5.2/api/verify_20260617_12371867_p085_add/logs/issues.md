# Issues

## Summary
- Case: `p085_add.c`, target function `p085_add`.
- Active C: `QCP_examples/CAV/verify_20260617_12371867_p085_add/verify_20260617_12371867_p085_add.c`.
- Active Coq: `SeparationLogic/examples/CAV/verify_20260617_12371867_p085_add`.
- Final audit: `bash SeparationLogic/examples/CAV/verify_20260617_12371867_p085_add/run_audit.sh` returned 0.

## Related examples consulted
- `QCP_examples/QCP_demos_LLM/sum.c` for array-loop invariant style.
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` for generated array VC proof patterns.

## Issues encountered and resolution
1. Missing loop invariant for summing even values at odd indices.
   - Symptom: initial C had only function contract and no loop invariant, so symexec/proof obligations could not connect the loop state to `problem_85_spec`.
   - Resolution: added predicate-first loop invariant with preserved input facts, array ownership, index bounds, range predicate, and accumulator property `s == sum_even_at_odd_upto(i, lv)`.

2. Loop arithmetic needed original input bounds inside the invariant.
   - Symptom: manual VCs for index arithmetic and loop preservation needed `0 <= lst_size` and `lst_size < INT_MAX` after entering the loop.
   - Resolution: strengthened invariant with the original range bounds, then reran symexec.

3. Manual proof obligations remained for quotient/index bounds and the mathematical step of `sum_even_at_odd_upto`.
   - Symptom: generated `p085_add_proof_manual.v` contained obligations for `p085_add_safety_wit_3`, `p085_add_safety_wit_4`, `p085_add_safety_wit_14`, `p085_add_entail_wit_1`, `p085_add_entail_wit_2_1`, `p085_add_entail_wit_2_2`, and `p085_add_return_wit_1`.
   - Resolution: completed all manual proofs using `pre_process`, `split_pure_spatial`, array cancellation, `Z.mul_quot_le`, `Z.quot_le_lower_bound`, `Z.quot_lt_upper_bound`, and unfolding of `sum_even_at_odd_upto` for the even/odd branch updates.

## Final status
- No `Admitted`, `admit`, `Abort`, or new `Axiom` remains in `p085_add_proof_manual.v`.
- `proof_auto.v` was not edited; its generated admissions are normal QCP output.
- Required audit succeeded.
