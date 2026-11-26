# Issues

- Initial generated Coq targets were absent. Added a checked loop invariant to the active QCP C file and ran symexec to generate the target files.
- `qcp-mcp` was not available to the annotation subagent. The subagent used scratch symexec and annotation-checking instead; scratch symexec finished successfully.
- Manual proof had six generated obligations with `Admitted.`. VC checking classified all as provable; the return specs required local fold-left/sum and mirror/rev reasoning.
- The vc-proving scripted worker pipeline was not used because this case prompt forbids reading or searching repo `scripts/`. The vc-proving subagent used serial scratch fallback and verified the scratch manual with `coqc`.
- Final symexec reported `manual proof file not updated. file open failed or file already exists.` The regenerated `goal`, `proof_auto`, and `goal_check` files were byte-identical to the preserved pre-refresh copies, and the existing manual proof remained clean.

References read:

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
