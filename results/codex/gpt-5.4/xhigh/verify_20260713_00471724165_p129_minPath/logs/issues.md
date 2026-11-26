# p129_minPath issues

## Scope

- Active C: `QCP_examples/CAV/verify_20260713_00471724165_p129_minPath/verify_20260713_00471724165_p129_minPath.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260713_00471724165_p129_minPath`

## Reference material actually used

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/{use-notes.md,symexec-refresh.md,coq-compilation.md,admitted-review-and-cleanup.md}`
- `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `tutorial/T3-assertion-and-invariant.md`
- `tutorial/T4-symbolic-execution.md`

## Confirmed issues and fixes so far

1. Initial `symexec` failed at the first nested read `grid[i][j]`.
   - Error: `Cannot derive the precondition of Memory Read` at the first inner-loop `if (grid[i][j] == 1)`.
   - Fix: added predicate-first scan invariants using `find_one_scan_state_129` / `find_one_state_129`, and opened the current row/cell explicitly with `IntPtrArray2::missing_i`, `IntArray::missing_i`, and `data_at(...)` before the read.

2. Neighbor-min computation then failed on direct neighbor reads and updates.
   - Error moved from the scan loop to the four `grid[...] < min` checks.
   - Fix: introduced staged neighbor facts with `checked_neighbor_min_129` and `min_neighbor_state_129`, plus per-direction row/cell-opening asserts for the current neighbor before each comparison.

3. Output-buffer construction then failed on writing `data[t]`.
   - Error: assignment execution failed at `data[t] = ...`.
   - Fix: strengthened the output loop with `output_prefix_129`, `IntArray::seg(data, 0, t, output_l)`, and an explicit `undef_data_at(data + t * sizeof(int), int)` bridge for the current write cell.

4. Final symexec pass then failed during local-variable cleanup for `t`.
   - Error: `Fail to Remove Memory Permission of t` at `return out`.
   - Fix: carried `t == k@pre` and the still-live `x/y/min` witness facts into the final `Assert` before `return`.

## Current status

- `symexec` now reaches the end of `minPath` successfully.
- Dependency-ordered `coqc` baseline succeeds for:
  - `deps/p129_minPath.v`
  - `p129_minPath_goal.v`
  - `p129_minPath_proof_auto.v`
  - `p129_minPath_proof_manual.v` (still contains generated `Admitted`)
  - `p129_minPath_goal_check.v`
- `qcp-mcp` was not available in this environment, so the official `annotation-checking` gate could only be approximated by direct `symexec` plus doc-guided review.

## Open work

- Replace all generated `Admitted` proofs in `p129_minPath_proof_manual.v`.
- Run the final no-`Admitted` / no-forbidden-lemma / cleanup check after proofs are real.
