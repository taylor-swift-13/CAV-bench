## Issues

- No contract/program mismatch was encountered.
- `p071_triangle_area_proof_manual.v` initially contained generated `Admitted.` placeholders for safety witnesses `10, 11, 12, 19, 20, 28, 29, 30` and return witnesses `1..7`.
- The proof work reduced to two stable patterns:
  - safety/overflow witnesses: `pre_process`, then either `dump_pre_spatial` plus `problem_71_pre_z` bounds, or direct `split` plus `change` on quoted pure goals;
  - return witnesses: unfold `problem_71_spec_z`, construct or refute `valid_triangle_71_z`, and close the residual `emp` goal with the existing hypothesis.
- Symexec was run exactly once from `QualifiedCProgramming/` after the required skill/doc read pass.
- Final compile sequence succeeded in the required order: `deps/p071_triangle_area.v -> p071_triangle_area_goal.v -> p071_triangle_area_proof_auto.v -> p071_triangle_area_proof_manual.v -> p071_triangle_area_goal_check.v`.

Final Result: Success
