# Issues

- Symexec initially failed on angle-bracket system includes at line 1. The active QCP mirror now uses only quoted verification headers; the function body is unchanged.
- Symexec then failed because `floorf` was undeclared. Added a plain prototype `float floorf(float number);` in the active annotated C so QCP can parse the existing call without changing the executable expression.
- The generated manual proof file has no manual obligations. `p002_truncate_number_proof_manual.v` is empty, and `VC_Correct` contains no witness theorem declarations.
- The first Coq compile failed because shared QCP support `.vo` artifacts were absent for generated imports such as `AUXLib.int_auto`. Built the required shared support modules locally, then reran the exact case compile sequence successfully.
- Requested legacy QCP docs `.agents/skills/vc-proving/SKILL.md`, `.agents/skills/annotation-filling/docs/annotation-rules.md`, `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`, and `.agents/skills/annotation-filling/docs/common-annotation-errors.md` are not present in this checkout. Used the current corresponding skill docs: `group-worker-proving` and the current annotation-filling docs.

Final Result: Success
