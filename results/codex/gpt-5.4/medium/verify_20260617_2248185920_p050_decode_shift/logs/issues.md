## Issues

1. `symexec` initially failed at `encode_shift` / `p050_decode_shift` loop entry with `Lack of assertions in some paths for the loop!`.
Resolution: added predicate-first loop invariants to both loops in `verify_20260617_2248185920_p050_decode_shift.c`, tracking the produced prefix list, its pointwise encode/decode relation, nonzero property, and `CharArray::full` / `CharArray::undef_seg` ownership split.

2. `proof_manual.v` was originally empty because the file already existed, so `symexec` warned `manual proof file not updated`.
Resolution: preserved the old empty file under `.tmp/`, regenerated `p050_decode_shift_proof_manual.v`, and discharged the six manual obligations for each function family: arithmetic safety, loop-step entailment, and return entailment.

3. Final-check `coqc` on bare deps failed due an external workspace residue: `Required library string_bridge matches several files in path`.
Resolution: updated this case's `run_audit.sh` to compile temporary copies of `deps/string_bridge.v` and `deps/p050_decode_shift.v` under `SeparationLogic/examples/CAV/verify_20260617_2248185920_p050_decode_shift/.tmp/audit_deps` with `-exclude-dir deps`, avoiding cross-case bare-library collisions without modifying unrelated workspaces.

## References Used

- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/char_array_strategy_proof.v`

Final Result: Success
