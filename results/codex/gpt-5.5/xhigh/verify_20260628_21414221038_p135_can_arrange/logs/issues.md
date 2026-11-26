# Issues

## Resolved

- Annotation subagent sessions did not return usable reports.
  - First `annotation-subagent` session exceeded the long-round threshold and did not return after status request; it was closed as an unrecoverable session.
  - Restarted `annotation-subagent` also timed out without a report and was closed.
  - Resolution: continued with the predicate-first annotation that uses the existing staged mathematical spec predicates. The failed delegation is recorded here; no subagent scratch result was reused.

- Initial symexec failed at the array read.
  - Error: `Cannot derive the precondition of Memory Read` at the loop body read `arr[i]`.
  - Cause: the semantic predicate `can_arrange_prefix(i, input_l, max)` was opaque to the array-read strategy, so the read precondition needed explicit index bounds.
  - Resolution: added explicit `0 <= i && i <= arr_size` to the loop invariant and a full body `Assert` with `0 <= i && i < arr_size` before the read.

- `p135_can_arrange_proof_manual.v` existed as an empty file after the failed generation, so successful symexec preserved it.
  - Resolution: filled the missing manual witness proofs directly in `p135_can_arrange_proof_manual.v`.

## References Used

- QCP official workflow and annotation/proof/final-check skill docs listed in the runner prompt.
- Style examples: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`.
- Proof examples: `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`, `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`.

## Final Status

- Symexec reached end of `p135_can_arrange`.
- Dependency-ordered `coqc` sequence passed for dep, goal, proof_auto, proof_manual, and goal_check.
- `p135_can_arrange_proof_manual.v` has no `Admitted`, no `Axiom`, and only witness lemmas.
- No case-local `.tmp`, `.aux`, `.vo`, `.glob`, `.vok`, or `.vos` artifacts remain outside the runner-owned busy `logs/.tmp` mount.
