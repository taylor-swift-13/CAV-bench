# Issues

- Initial symexec ran cleanly on `QCP_examples/CAV/verify_20260718_0728559089_p157_right_angle_triangle/verify_20260718_0728559089_p157_right_angle_triangle.c`.
- The first manual proof attempts over-approximated the proof surface and caused Coq compile failures in `p157_right_angle_triangle_proof_manual.v`.
- Root cause for the final `goal_check` failure was an auto/manual split mismatch. `p157_right_angle_triangle_proof_auto.v` owns the safety witnesses, while `p157_right_angle_triangle_proof_manual.v` must only carry the return witnesses.
- Resolved by trimming `p157_right_angle_triangle_proof_manual.v` to the four return witness proofs only, then doing a clean rebuild of the generated `.vo/.glob/.vok/.vos` artifacts.
- Final dependency-ordered compile passed for:
  - `deps/p157_right_angle_triangle.v`
  - `p157_right_angle_triangle_goal.v`
  - `p157_right_angle_triangle_proof_auto.v`
  - `p157_right_angle_triangle_proof_manual.v`
  - `p157_right_angle_triangle_goal_check.v`
