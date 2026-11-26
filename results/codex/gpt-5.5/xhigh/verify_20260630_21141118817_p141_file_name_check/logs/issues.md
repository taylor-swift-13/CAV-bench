# Issues

## Summary

- The staged C file initially had function contracts but no internal assertions or loop invariant for `p141_file_name_check`.
- `qcp-mcp` was unavailable to the annotation subagent, so annotation validation used redirected scratch `symexec` under the active case `.tmp` directory.
- The first annotation candidate failed scratch symexec with `Fail to Remove Memory Permission of suffix`; preserving live scalar locals in full assertions fixed the resource-reclaim issue.
- Official symexec generated 29 manual witness obligations with `Admitted.` placeholders; these were proved in vc-proving scratch and integrated into the official `p141_file_name_check_proof_manual.v`.

## Resolution

- Added predicate-first C annotations using existing staged spec definitions only; `annotation_scratch_lib_changes: empty`.
- Added loop invariant tying `numdigit` and `numdot` to `digit_count_upto(i, l)` and `dot_count_upto(i, l)`, while preserving `CharArray::full` ownership and nonzero character facts.
- Proved all generated manual witness lemmas without adding helper lemmas, top-level definitions, axioms, or admitted proofs.
- Final official symexec and dependency-ordered Coq compilation passed.

## References Read

- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/char_array_strategy_proof.v`

## Blockers

- No `contract_program_mismatch_blocker` found.
