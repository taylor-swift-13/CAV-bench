# Issues Log — p115_max_fill (verify_20260627_17073222780_p115_max_fill)

## Case Summary
- Target function: `max_fill` (2D grid bucket-fill trip count)
- Input C: `QCP_examples/CAV/verify_20260627_17073222780_p115_max_fill/verify_20260627_17073222780_p115_max_fill.c`
- Deps spec: `deps/p115_max_fill.v` (pre-staged, read-only)

## Issue 1: Missing loop invariants and assertions
- **Phenomenon**: The staged C file had function-level Require/Ensure with spec predicates (problem_115_pre_z, problem_115_spec_z, trips_prefix_z, row_sum_prefix_z) but no Inv Assert or Assert blocks for the two nested loops.
- **Root cause**: Annotation was only partially filled — the function contract existed but verification annotations for loop state were absent.
- **Fix**: Added outer-loop Inv Assert (tracking out == trips_prefix_z(rows, i, capacity@pre)), pre-inner-loop Assert (memory split via IntPtrArray2::missing_i + data_at + IntArray::full, sum == row_sum_prefix_z(..., 0)), inner-loop Inv Assert (tracking sum == row_sum_prefix_z(Znth(i, rows, nil), j)), and post-inner-loop Assert (full memory restored, sum == row_sum_prefix_z(..., grid_cols@pre)).
- **Reference patterns**: QCP_examples/QCP_demos_LLM/2DIntPtrArray.c (memory model for int** 2D array with IntPtrArray2::missing_i / data_at / IntArray::full).
- **Status**: Resolved.

## Issue 2: Manual proof obligations
- **Phenomenon**: symexec generated 9 manual proof obligations (3 safety, 6 entail, 1 return) with Admitted.
- **Approach**: Proved all obligations using separation logic tactics (pre_process_default, entailer!, sep_apply_l_atomic, cancel), deps lemmas (row_sum_prefix_z_step, trips_prefix_z_step_from_sum, trips_prefix_z_nonneg_bound_step, problem_115_spec_z_of_trips_prefix), and lia/nia for arithmetic.
- **Status**: All proofs compile, no Admitted or extra Axiom remains.

## No contract_program_mismatch_blocker
- Contract and program semantics are consistent. The spec problem_115_spec_z correctly describes the C algorithm's mathematical behavior via trips_prefix_z.
