# Issues

## Resolved

- Missing import wiring: regenerated `p038_decode_cyclic_goal.v` initially failed with `The reference ascii_range was not found in the current environment`. Fixed by adding `/*@ Import Coq Require Import string_bridge */` to the active annotated C and rerunning symexec.
- Manual VC obligations: `p038_decode_cyclic_proof_manual.v` contained eight admitted witness lemmas after symexec. All eight were replaced with real proofs. No helper lemmas, definitions, axioms, or admits were left in the final manual file.
- Command typo during an intermediate `goal_check` run: one local `coqc` command had a malformed `-R compcert_lib compcert.lib` segment. Reran with the exact prompt load path and it passed.

## References Used

- Repo CAV verify skill: `../skills/verify/SKILL.md`
- QCP skills/docs: verification-orchestrator, annotation-filling/checking, vc-checking/proving, final-check, annotation rules, predicate-first annotation, builtin array/string support, array predicate selection, vc proof tactics, final-check docs.
- Related QCP examples: `QCP_examples/QCP_demos_LLM/chars.c`, `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`, char-array strategy proof references.

## Contract Status

No `contract_program_mismatch_blocker` was found. The original executable code and function contract were preserved; only verification annotations/imports and manual witness proofs were changed.
