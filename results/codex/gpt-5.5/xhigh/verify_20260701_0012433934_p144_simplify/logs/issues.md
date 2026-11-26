# Issues

## Annotation

- `qcp-mcp` was unavailable to `annotation-subagent`; the candidate annotation was semantically checked, then main used formal `symexec` as the gate.
- First `symexec` failure: memory-read precondition at the first `x[i]` slash loop. Fix: expose `0 < sx < lenx` and `0 < sn < lenn` in loop/full assertions from `fraction_parts`.
- Second/third `symexec` failures: local cleanup failed for `n_len` and then `i`. Fix: preserve `x_len == lenx`, `n_len == lenn`, and final `i == lenn` in the last full assertion.

## Proof

- `goal_check.v` initially failed because `p144_simplify_proof_manual.v` was empty and `proof_of_p144_simplify_safety_wit_7` was missing.
- `vc-checking-subagent` classified all missing witnesses as proofable or needs-lemma, with no annotation rework required.
- `vc-proving-subagent` completed all missing witness proofs in scratch using serial fallback; no helper lib changes were needed.

## Final Check

- Final `symexec` reached the end of `p144_simplify`.
- Dependency-ordered `coqc` sequence passed for `string_bridge.v`, `p144_simplify.v`, `p144_simplify_goal.v`, `p144_simplify_proof_auto.v`, `p144_simplify_proof_manual.v`, and `p144_simplify_goal_check.v`.
- Formal manual proof scan found no `Admitted`, extra `Axiom`, helper definitions, or forbidden top-level declarations.

No `contract_program_mismatch_blocker` was found.
