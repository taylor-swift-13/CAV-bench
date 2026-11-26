RTE/UB audit:
- `strlen` contracts require valid zero-terminated byte arrays via `CharArray::full(..., app(l, cons(0, nil)))` plus nonzero interior-byte constraints, so both scans are bounded.
- `i + j` stays within `[0, n - 1]` when the inner comparison executes because the outer loop only runs after `0 < m <= n`, `0 <= i <= n - m`, and `0 <= j < m`.
- `out += 1` cannot overflow under the precondition `n < INT_MAX` because at most one match is counted per outer-loop iteration, and there are at most `n` such iterations.
- The separation-logic contract models `str` and `substring` as disjoint readable buffers.

Gate notes:
- `coqc ../mid/humaneval/p018_how_many_times.v` passed.
- `check_spec_wellformed ../mid/humaneval/p018_how_many_times.c` could not be run because `check_spec_wellformed` is not available in the current shell environment (`/bin/bash: check_spec_wellformed: command not found`).
