# Issues

- `qcp-mcp` was not available to `annotation-subagent`; the annotation round used static checking, then main validated with successful formal symexec.
- The normal vc-proving script worker pipeline was not used because this runner prompt forbids reading or using `scripts/`; `vc-proving-subagent` used serial scratch fallback and returned a compiled handoff manual.
- Manual obligations generated: 21 witness lemmas in `p118_get_closest_vowel_proof_manual.v`; all were proved and compiled.
- No `contract_program_mismatch_blocker` was found.

References read:
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/kmp_rel_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`

Resolution:
- Added predicate-first loop/return annotations to the active C file.
- Regenerated QCP goal/auto/manual/check files with symexec.
- Integrated the verified scratch manual proofs into the formal manual proof file.
- Final symexec and dependency-ordered coqc sequence passed.
