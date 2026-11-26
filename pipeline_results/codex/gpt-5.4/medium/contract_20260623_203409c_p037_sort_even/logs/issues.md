Issue 1: The raw reference implementation uses `float *` plus `qsort`, but the allowed QCP references for this task only document builtin integer/character/pointer array predicates and do not provide a documented float-array contract pattern.

Resolution: The generated contract specializes the task to `int` arrays and rewrites the implementation to a verification-friendly copy-plus-even-index insertion sort. This preserves the intended integer-array behavior from the raw examples while avoiding an undocumented float-array proof surface.

Issue 2: Contract attempt 1 failed the wellformed gate before symexec because the generated C used angle-bracket system headers.

Resolution: Attempt 2 removed all system headers, kept only the required bare verification headers, replaced direct `malloc` usage with a QCP-style external helper contract, and kept the file free of verify-stage `Inv` / `Assert` / `which implies` / `where` annotations.

Issue 3: Contract attempt 2 still failed the wellformed gate with `Cannot take the address of an rvalue`, which is consistent with QCP not accepting the by-value struct return shape used by the generated contract.

Resolution: Attempt 3 rewrites `p037_sort_even` to return `int *` directly instead of a struct-by-value result. On success, the returned array always has logical length `l_size`, so the raw struct field `size` was semantically redundant. Allocation failure is still modeled explicitly by returning `0`.

Issue 4: The official `check_spec_wellformed` runner gate is not installed in the current shell, so this run cannot confirm the mandated wellformed result locally.

Resolution: I updated the contract to match the QCP contract restrictions and passed the available local checks on the task file (`gcc -fsyntax-only`, forbidden-annotation scan, and angle-bracket include scan). Official wellformed confirmation remains pending on a machine that exposes the contract runner.

## Contract Well-Formedness Retry Status

- Current attempt: `3`
- Previous failing stage: `contract-wellformed-gate`
- Previous exit code: `30`
- Current generated C: `../mid/humaneval/p037_sort_even.c`
- Current hypothesis addressed: remove unsupported by-value struct return and keep only pointer-level `__return` assertions
