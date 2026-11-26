Issue 1

Initial `symexec` failed at `verify_20260627_11053414496_p115_max_fill.c:68` with `Cannot derive the precondition of Memory Read`.
Cause: the original loop body read `grid[i][j]` without opening the `IntPtrArray2` resource into the current row pointer and row array resource.
Fix: added outer/inner loop annotations based on `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`, with
- outer invariant `out == trips_prefix_z(rows, i, capacity@pre)`
- pre-inner assert splitting `IntPtrArray2::full` into `IntPtrArray2::missing_i + data_at(row_ptr) + IntArray::full(row_ptr, ...)`
- inner invariant `sum == row_sum_prefix_z(Znth(i, rows, nil), j)`
- post-inner assert restoring `IntPtrArray2::full`

Issue 2

After `symexec`, `p115_max_fill_proof_manual.v` was absent/empty, so `goal_check` failed on missing manual witnesses such as `proof_of_max_fill_safety_wit_6`.
Fix: created `p115_max_fill_proof_manual.v` and filled the required witnesses by reusing the proof shape from `SeparationLogic/examples/QCP_demos_LLM/two_d_int_ptr_array_proof_manual.v`, with case-specific adaptations:
- `row_sum_prefix_z_step` for `proof_of_max_fill_entail_wit_4`
- `trips_prefix_z_step_from_sum` for `proof_of_max_fill_entail_wit_6_1` and `proof_of_max_fill_entail_wit_6_2`
- `problem_115_spec_z_of_trips_prefix` for `proof_of_max_fill_return_wit_1`

Issue 3

Final cleanup removed generated `.aux` files, but sandbox-managed directories remained under `logs/.tmp/`:
- `.agents`
- `.codex`
- `codex-bwrap-synthetic-mount-targets-1000`
Their regular contents were deleted where permitted; the remaining directories were reported as busy/device-managed by the environment.

References read during this run

- `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`
- `SeparationLogic/examples/QCP_demos_LLM/two_d_int_ptr_array_proof_manual.v`
- `SeparationLogic/examples/CAV/verify_20260627_11053414496_p115_max_fill/deps/p115_max_fill.v`

Final Result: Success
