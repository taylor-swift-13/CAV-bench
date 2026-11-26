## Issues

- Symexec initially failed at `QCP_examples/CAV/verify_20260613_0812265615_p085_add/verify_20260613_0812265615_p085_add.c:33` with `Lack of assertions in some paths for the loop!`.
- Fix: added one `Inv Assert` to the `for` loop, preserving the contract and executable C while tracking:
  `0 <= i && 2 * i <= lst_size`, `s == sum_even_at_odd_upto(i, lv)`, and the unchanged array/resource facts.
- After symexec, `goal_check` failed because `p085_add_proof_manual.v` was empty while manual obligations remained:
  `proof_of_p085_add_safety_wit_14`, `proof_of_p085_add_entail_wit_1`, `proof_of_p085_add_entail_wit_2_1`, `proof_of_p085_add_entail_wit_2_2`, `proof_of_p085_add_return_wit_1`.
- Fix: completed those manual proofs in `SeparationLogic/examples/CAV/verify_20260613_0812265615_p085_add/p085_add_proof_manual.v`.
- Reference cases/docs actually consulted:
  `QCP_examples/QCP_demos_LLM/sum.c`
  `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  `tutorial/T2-pre-post-condition.md`
  `tutorial/T3-assertion-and-invariant.md`
- Final audit command:
  `bash SeparationLogic/examples/CAV/verify_20260613_0812265615_p085_add/run_audit.sh`
  returned `0`.

Final Result: Success
