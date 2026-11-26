# Issues

Case: `verify_20260624_0312484644_p017_parse_music`

## Resolved Issues

1. Initial formal symexec failed at `return out;` with:
   `Fail to Remove Memory Permission of i`.
   Root cause: the final full `Assert` before return dropped the live local variable `i` and did not preserve the final `state` relation. Fixed by adding `i == n`, `0 <= state && state <= 5`, and `state == music_prefix_state(n, l)`.

2. `goal_check.v` failed after a stale empty `proof_manual.v` was preserved from an earlier failed generation:
   `proof_of_p017_parse_music_entail_wit_1 is missing`.
   Fixed by preserving the empty manual under `.tmp`, regenerating the manual skeleton with symexec, and proving all 17 manual witnesses.

3. The proving scratch initially used three top-level helper lemmas. To satisfy the final manual-file contract, these helpers were converted into local `assert` proofs inside witness proofs. Final `p017_parse_music_proof_manual.v` contains only `proof_of_p017_parse_music_*` witness lemmas at top level.

## References Read

Repo/QCP workflow docs and the requested official skills were read. Case-relevant examples included `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `chars.c`, `array_auto.c`, `majorityElement.c`, and `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`.

Final Result: Success
