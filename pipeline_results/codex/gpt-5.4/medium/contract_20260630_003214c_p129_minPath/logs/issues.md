Model note: replaced raw `(int*)malloc(...)` with the required typed stub `malloc_int_array`, so the contract models allocation as non-null and removes the unreachable allocation-failure branch from the reference code.

Spec design note: `MinPathValues129` uses a verify-friendly mathematical characterization of the result sequence: alternate `1` with the smallest value adjacent to the unique cell containing `1`. This avoids a Rocq algorithm mirror while still stating the task-level effect under the permutation-grid precondition.

RTE/UB audit:
- Required `2 <= n` so the unique cell containing `1` always has at least one grid neighbor.
- Required `n * n <= INT_MAX` because the C code computes `n * n` in `int`.
- Required `1 <= k && k < INT_MAX` for the allocation size, loop bounds, and returned array length.
- Required `PermutationGrid129(n, rows)` so the search for value `1` succeeds and every cell value stays within the intended mathematical range.
