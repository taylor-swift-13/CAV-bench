No issues encountered.

RTE/UB audit:
- `IntPtrArray2::full(grid, grid_rows, rows)` plus per-row length constraints make every `grid[i][j]` access in-bounds.
- `1 <= capacity` excludes division by zero.
- Because every cell is in `{0, 1}` and `grid_rows, grid_cols <= 100`, each row sum is in `[0, 100]`, each per-row bucket count is in `[0, 100]`, and the accumulated result is at most `10000`, so all signed-int arithmetic in the function stays within range.
- The function is read-only on `grid`; the postcondition preserves the same matrix resource.
