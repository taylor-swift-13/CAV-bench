# Issues

## Resolved

- `qcp-mcp` was unavailable to the annotation subagent (`qcp-mcp`, `qcp`, and `qcp-cli` not found). The candidate annotation was still reviewed against the QCP docs and then validated with the available `linux-binary/symexec` gate.
- First `symexec` failed at function return with `Fail to Remove Memory Permission of m`. The full assertion after the optional swap and the loop invariant were missing a nontrivial fact mentioning local `m`, so QCP dropped the local store resource. Added `(m == 0 || m == a0)` to retain it.
- Initial successful `symexec` could not update the manual proof file because a zero-byte `p163_generate_integers_proof_manual.v` already existed. Preserved generated targets under the active Coq `.tmp`, moved the empty manual aside, and reran `symexec` to generate the manual skeleton.
- `goal_check.v` required 12 manual witness proofs. The VC checking phase classified all as proofable. The proving phase produced helper facts over `generate_prefix_list`; because the runner final compile sequence does not compile a new case-local lib, those helper proofs were integrated as local assertions inside the witness proofs rather than as top-level helper lemmas.

## References Used

- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/array_auto.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

## Final Status

No contract/program mismatch blocker was found. Final `symexec` and dependency-ordered Coq compilation passed.
