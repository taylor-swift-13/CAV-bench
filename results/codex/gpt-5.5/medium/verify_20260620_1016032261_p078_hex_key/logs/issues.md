# Issues

## Loop annotation missing

- Symptom: initial symexec failed at `verify_20260620_1016032261_p078_hex_key.c:60:4` with `Lack of assertions in some paths for the loop`.
- Resolution: added a predicate-first loop invariant preserving the char buffer and stating the prefix semantic progress fact `out == count_prime_hex_upto(i, l)`.
- Reference cases/docs used: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/chars.c`, builtin char-array/string guidance.

## Manual VC coverage

- Symptom: after symexec, `goal_check.v` first failed with missing `proof_of_p078_hex_key_safety_wit_9`.
- Missing manual witnesses: safety `9, 11, 13, 15, 17, 19`, entail `1`, entail `2_1` through `2_7`, and return `1`.
- Resolution: filled `p078_hex_key_proof_manual.v` with real witness proofs. The proofs inline the needed prefix-count bound and one-step `count_prime_hex_upto` reasoning without adding helper lemmas, definitions, axioms, or admitted obligations.

## Coq load-path pollution

- Symptom: compiling with the required `-R examples SimpleC.EE` load path found duplicate bare `string_bridge.vo` files, including a stale generated object from another CAV workspace.
- Resolution: quarantined the stale generated object so this case's exact dependency-ordered compile sequence could resolve the active case deps. No source file or `.v` dependency was modified.

## Cleanup residual

- Active case `.aux` files and active Coq `.tmp` scratch artifacts were removed after final compile.
- `logs/.tmp` contains live sandbox mount points (`.agents`, `.codex`, and synthetic mount entries) that were busy from the current tool process and could not be deleted in-process.
