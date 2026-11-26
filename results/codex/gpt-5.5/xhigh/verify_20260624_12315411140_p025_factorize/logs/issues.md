# Issues

## Resolved

- Initial symexec failed at the factorization loop with `Lack of assertions in some paths for the loop`. Added a predicate-first `Inv Assert` using the existing imported `factorize_loop_state`, plus array prefix/suffix resources and struct field resources.
- First loop invariant draft used `out@pre` and `data@pre` for locals created after function entry. Symexec reported `cannot find the program variable out ... in assertion`; removed those invalid local `@pre` bridges.
- First vc-proving round blocked on `p025_factorize_entail_wit_3` with residual `&( "n") # Int |-> n |-- emp`. Added `store(&n, n)` to the post-loop assertions so the local `n` resource is preserved through the assertion boundary.

## Final Checks

- Symexec reached the end of `p025_factorize`.
- Dependency, goal, proof_auto, proof_manual, and goal_check all compiled in the prescribed order.
- `p025_factorize_proof_manual.v` contains only witness lemmas and has no `Admitted`, `Axiom`, `Definition`, `Fixpoint`, `Inductive`, or `Notation`.
- Read-only `deps/p025_factorize.v` was not modified.

Final Result: Success
