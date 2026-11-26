Issues fixed in this run:

- Added a loop invariant strong enough to preserve the filtered prefix relation, output bounds, and array ownership through the `for` loop.
- Kept `data != 0` and the split between initialized and uninitialized output segments in the invariant so symexec could justify the write and final return shape.
- Reused the previous proof structure after symexec regeneration and rebuilt `goal.v` plus `proof_auto.v` before `proof_manual.v` to avoid stale `.vo` assumptions.

Read-only references consulted:

- `../skills/verify/SKILL.md`
- `QualifiedCProgramming/.agents/skills/...` required skill and doc set from the prompt
- `QCP_examples/QCP_demos_LLM/array_auto.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`

Final Result: Success
