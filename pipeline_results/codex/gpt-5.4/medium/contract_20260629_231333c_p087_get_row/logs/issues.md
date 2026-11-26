Contract rewrite:
- Kept the previous safe upper-bound allocation rewrite for the raw `realloc` path: the function now allocates `2 * total_cells` integers up front, where `total_cells` is the sum of all row lengths. This is extensionally equivalent because each input cell contributes at most one output coordinate pair.
- Replaced the by-value `IntArray` return with a heap-allocated `IntArray *` result box via a typed stub `malloc_int_array_box`. The first attempt failed QCP wellformedness because the postcondition used `__return.data` / `__return.size`, which requires taking the address of a by-value aggregate rvalue. The retry uses the QCP-supported pointer-return pattern `__return->data` / `__return->size`, matching official examples.

RTE/UB audit:
- Required `0 <= rows && rows < INT_MAX`.
- Required `Zlength(rows_l) == rows` and `Zlength(size_l) == rows`.
- Required every row length to match the corresponding nested row and stay nonnegative:
  `(forall (i: Z), (0 <= i && i < rows) => 0 <= size_l[i] && size_l[i] == Zlength(rows_l[i]))`.
- Required `0 <= sum(size_l)` and `2 * sum(size_l) < INT_MAX` so:
  - `total_cells += row_sizes[i]` never overflows,
  - `malloc_int_array(total_cells * 2)` stays within the allocator stub bound,
  - `out->data[out->size * 2]` and `out->data[out->size * 2 + 1]` stay within signed-int index arithmetic.
- The inner loop only reads `lst[i][j]` when `0 <= j < row_sizes[i]`; when `row_sizes[i] == 0`, the initialization `j = row_sizes[i] - 1` yields `-1` and the loop body is skipped.

Gate notes:
- `gcc -fsyntax-only -I../mid/humaneval -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p087_get_row.c`: passed after the retry rewrite.
- No verify-stage annotations remain in `../mid/humaneval/p087_get_row.c` (`rg -n "Assert|Inv|which implies|where" ../mid/humaneval/p087_get_row.c` returned no matches).
- Companion `.v`: not created, because the function contract states the mathematical effect directly and adds no external functional predicate.
- Exact QCP contract runner: not available in this shell (`command -v check_spec_wellformed`, `command -v symexec`, `command -v qcp-mcp`, and `command -v sac_c_parser` all returned no executable path). I therefore fixed the concrete cause from attempt 1 and validated with the locally available compiler gate, but I could not rerun the identical external wellformed gate inside this environment.
