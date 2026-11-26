# Issues

## Annotation

- Issue: the staged C file had function contracts but no loop invariants for `contains` or the main `p034_unique` loop.
- Resolution: added complete `Inv Assert` blocks. `contains` tracks prefix nonmembership with `list_not_contains(x, sublist(0, i, l))`. `p034_unique` tracks the first-occurrence unique prefix with `unique_first_loop(input_l, i, output_l)`, the struct fields, input preservation, and `data` split into initialized `seg` plus remaining `undef_seg`.
- Spec review: `deps/p034_unique.v` was left read-only. `problem_34_spec` is a mathematical sorted/no-duplicate/membership spec. No spec or dep changes were needed.

## Proof

- Issue: generated `p034_unique_proof_manual.v` contained 8 manual obligations with `Admitted`.
- Resolution: proved all 8 witness lemmas in `p034_unique_proof_manual.v`. Helper facts for `seen_values` and `unique_first_loop` were kept local inside witness proofs; no top-level helper lemmas, definitions, axioms, or dep edits were introduced.

## Workflow Notes

- The concurrent vc-proving script pipeline was not used because the runner boundary forbids reading or using repository `scripts/`. The fixed `vc-proving-subagent` used serial fallback on case-local `.tmp` scratch and returned a `coqc`-checked handoff.
- Final symexec emitted: `Warning: manual proof file not updated. file open failed or file already exists.` This is expected because the manual proof file already existed and was preserved; the subsequent dependency-ordered `coqc` sequence passed.

## References Read

- Repo skill: `../skills/verify/SKILL.md`.
- QCP skills/docs listed in the prompt, including verification orchestrator, annotation filling/checking, VC checking/proving, and final-check docs.
- Style examples: `QCP_examples/QCP_demos_LLM/majorityElement.c`, `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/sortArray2.c`, `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`, and `SeparationLogic/examples/QCP_demos_LLM/sortArray2_proof_manual.v`.
