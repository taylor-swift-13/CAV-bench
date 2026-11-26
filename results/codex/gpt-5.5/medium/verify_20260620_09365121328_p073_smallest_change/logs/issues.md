# Issues

## Resolved

- Initial C file had no loop invariant for `p073_smallest_change`, so symexec would generate unproved loop/return obligations. Added a checked loop invariant connecting `out` with `count_half_mismatches_upto(i, lv)` and preserving `IntArray::full`.
- Manual proof obligations were generated for five witnesses:
  - `p073_smallest_change_safety_wit_9`
  - `p073_smallest_change_entail_wit_1`
  - `p073_smallest_change_entail_wit_2_1`
  - `p073_smallest_change_entail_wit_2_2`
  - `p073_smallest_change_return_wit_1`
- Proved the obligations in `p073_smallest_change_proof_manual.v` using local arithmetic/count facts only. No top-level helper definitions or axioms were added.

## Checks

- Symexec reached the end of `p073_smallest_change` and reported success.
- Dependency-ordered coqc sequence passed for staged dep, goal, proof_auto, proof_manual, and goal_check.
- `p073_smallest_change_proof_manual.v` has no `Admitted.` or extra `Axiom`.

## Cleanup Note

- Case `.tmp` scratch and `.aux` files were removed.
- `logs/.tmp` is a sandbox-managed mounted workspace support directory and could not be deleted because entries were busy; it contains sandbox support mounts, not case proof artifacts.
