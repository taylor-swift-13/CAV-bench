# Issues

- Initial C annotation had no loop invariants, so symexec had no generated proof targets.
- Proving exposed missing `k` bounds in the output-loop initialization VC (`p120_maximum_entail_wit_4`). Fixed by adding `0 <= k && k <= arr_size` and `0 <= arr_size - k` to the post-copy assertion.
- Proving then exposed the same missing bounds at the copy-loop exit VC (`p120_maximum_entail_wit_3`). Fixed by adding the same bounds to the first copy-loop invariant.
- `proof_auto.v` already provided `proof_of_p120_maximum_partial_solve_wit_7_pure`; the duplicate manual proof was removed so `goal_check.v` could include both modules.
- Helper reasoning from proving scratch was inlined locally inside `proof_of_p120_maximum_return_wit_1` because the staged `deps/` spec is read-only and the final-check command sequence does not compile an extra helper lib.

Final Result: Success
