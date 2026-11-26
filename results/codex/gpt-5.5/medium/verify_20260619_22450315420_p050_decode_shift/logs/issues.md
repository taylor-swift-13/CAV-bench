# Issues

Case: `p050_decode_shift`

## Resolved Issues

1. Symexec initially failed at the `encode_shift` loop with:
   `Error: Lack of assertions in some paths for the loop`.
   Resolution: added predicate-first loop invariants for both `encode_shift` and `p050_decode_shift`, tracking the written output prefix, source preservation, nonzero prefix characters, and `CharArray::full` / `CharArray::undef_seg` ownership.

2. Final `goal_check` initially failed because `p050_decode_shift_proof_manual.v` was empty and generated coverage was missing 12 witness proofs, starting with:
   `proof_of_encode_shift_safety_wit_4`.
   Resolution: proved the 12 omitted witnesses in `p050_decode_shift_proof_manual.v`; no helper lib changes were needed.

## References Read

- `../skills/verify/SKILL.md`
- QCP skills: `verification-orchestrator`, `annotation-filling`, `annotation-checking`, `vc-checking`, `vc-proving`, `final-check`
- QCP docs: annotation rules, predicate-first annotation, common annotation errors, builtin array/string support, spec quality checklist, vc-proving docs, final-check docs
- Examples: `QCP_examples/QCP_demos_LLM/chars.c`, `QCP_examples/QCP_demos_LLM/kmp_rel.c`

## Final Status

No `contract_program_mismatch_blocker` was found. Symexec and dependency-ordered Coq final-check completed successfully.

Final Result: Success
