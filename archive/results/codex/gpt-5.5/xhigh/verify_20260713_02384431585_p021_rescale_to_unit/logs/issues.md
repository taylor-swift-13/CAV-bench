# Issues

## QCP parser compatibility

- Initial symexec failed on angle-bracket system includes at `#include <stdbool.h>`.
- After switching to QCP verification headers only, symexec next required standard-header surface items:
  - `size_t` was unavailable after removing `<stddef.h>`, so a local `typedef unsigned long size_t;` was added.
  - `malloc` needed a declaration, so `void *malloc(size_t size);` was added.
  - `NULL` was unavailable after removing standard headers, so the branch was normalized to `(void *)0`.
- These edits preserve the target function body semantics for QCP parsing and do not change the function contract.

## Verification status

- Final symexec reached the end of `p021_rescale_to_unit`.
- `p021_rescale_to_unit_proof_manual.v` is empty; no manual VC obligations were generated.
- Ordered Coq checks passed for the staged dependency, generated goal, proof_auto, empty proof_manual, and goal_check.
- Final scans found no `Admitted.`, `Axiom`, aborted split goals, manual helper declarations, or forbidden lemma usage in the manual/spec surface.

## References read

- Repo/QCP rules: `../skills/verify/SKILL.md`, `.agents/skills/*/SKILL.md`, and requested QCP docs.
- Allowed example/style references: `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/array_auto.c`, `QCP_examples/QCP_demos_LLM/dll_auto.c`, `QCP_examples/QCP_demos_LLM/sortArray.c`, `QCP_examples/QCP_demos_LLM/2DIntArray.c`.
