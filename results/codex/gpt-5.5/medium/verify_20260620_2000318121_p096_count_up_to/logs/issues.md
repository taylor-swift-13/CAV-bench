# Issues

## Resolved

- Initial `symexec` on the staged C exited with code 139 and produced stale generated files. After adding predicate-first loop invariants, `symexec` reached the end of `p096_count_up_to`.
- First invariant placement was rejected by QCP: `Expected loop after loop invariant`. Fixed by moving `Inv Assert` blocks immediately before each `for` statement.
- The first candidate invariant used invalid local `@pre` references for `out` and `data`. Removed those bridges and kept current pointer values through the spatial assertions.
- `vc-checking` found `p096_count_up_to_return_wit_2` needed pure `out != 0`. Added `out != 0` to both outer and inner loop invariants and regenerated goals.
- Manual proofs required number-theory/list helper lemmas for prime scan correctness. Added proved case-local helper module `p096_count_up_to_helper.v` and completed all witness proofs in `p096_count_up_to_proof_manual.v`.

## Checks

- `symexec` reaches EOF on the active annotated C.
- Dependency-ordered Coq compile passed for: staged dep, goal, proof_auto, proof_manual, and goal_check.
- Additional case-local helper `p096_count_up_to_helper.v` compiles and is imported by proof_manual.
- Final audit found no `Admitted.` or extra `Axiom` in `p096_count_up_to_proof_manual.v` or `p096_count_up_to_helper.v`.

## Notes

- `qcp-mcp` was unavailable to annotation subagents; official `symexec` was used as the executable annotation gate.
- The busy sandbox support directories under `logs/.tmp` could not be deleted by the OS, but the active Coq `.tmp` scratch and all `.aux` files were removed.

Final Result: Success
