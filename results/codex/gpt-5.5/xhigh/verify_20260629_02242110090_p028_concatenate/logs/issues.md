# Issues

## qcp-mcp unavailable

- Phase: annotation
- Symptom: the annotation subagent could not satisfy the `qcp-mcp` gate because no `qcp-mcp`, `qcp_mcp`, or `qcp` executable was available on PATH.
- Resolution: used the provided formal `linux-binary/symexec` command as the available QCP check, iterated on concrete symexec failures, and reached end of symbolic execution.

## Annotation repair

- Initial failure: `cannot find the program variable cur` at the first `cur = strings[i]` full assertion.
- Fix: preserved the live local `cur` value across full assertions/invariants with an existential `cur_v`.
- Second failure: `Cannot derive the precondition of function strlen`.
- Fix: aligned the `store_string` call-site predicate with the concrete `where str = row_payload_z_28(Znth(i, rows, nil))` expression.
- Third failure: `Fail to Remove Memory Permission of len` at return.
- Fix: preserved final `len` and `len0` local-store facts in the final assertion.

## Coq load-path artifact

- Symptom: `p028_concatenate_goal.v` initially failed because Coq found two compiled bare `p028_concatenate.vo` artifacts.
- Resolution: moved the stale compiled artifact from an older workspace out of Coq's visible module name, then rebuilt the active dependency and generated files in order.

## Manual VC proof

- Missing manual witnesses: `entail_wit_1`, `2`, `3`, `4`, `5`, `7`, `9`, `10`, `11`, `12`, `13`, `14`, `16`, `17`.
- Resolution: integrated scratch-validated witness proofs into `p028_concatenate_proof_manual.v`.
- Final status: symexec, dependency-ordered Coq compilation, manual proof audit, and forbidden lemma scan passed.
