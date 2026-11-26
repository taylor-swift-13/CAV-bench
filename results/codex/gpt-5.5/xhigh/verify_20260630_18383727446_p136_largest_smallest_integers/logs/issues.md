# Issues

## Encountered

- Initial C annotation lacked a loop invariant for the array scan. Added a predicate-first invariant over the processed prefix using the staged contract predicate.
- First symexec after annotation failed at return cleanup with `Fail to Remove Memory Permission of i`. Fixed by preserving live local stores in the final assertion.
- VC checking found post-assert resource/equality mismatches in `entail_wit_4` and `return_wit_1`. Fixed by rewriting the invariant and post-loop assertions to use ghost-backed local store values.
- `goal_check.v` initially failed because the manual proof file had no discharged witness proofs. Added real proofs for all 12 generated manual witness obligations.
- One local compile command typo was rerun with the exact required QCP final-check command; it was not a code or proof issue.

## Resolution

- Final symexec reached the end of the target function and regenerated the generated goal artifacts.
- Final dependency-ordered `coqc` passed for the staged dependency, goal, proof_auto, proof_manual, and goal_check files.
- `p136_largest_smallest_integers_proof_manual.v` contains only the generated witness lemma proofs and no helper declarations, `Admitted`, or `Axiom`.
- No contract/program mismatch was found.

## References Used

- QCP demo examples from `QCP_examples/QCP_demos_LLM`: `sum.c`, `majorityElement.c`, and `array_cases.c`.
- Proof style examples from `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` and `majorityElement_proof_manual.v`.
