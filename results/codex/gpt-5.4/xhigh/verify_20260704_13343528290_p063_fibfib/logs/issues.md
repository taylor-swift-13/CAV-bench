# p063_fibfib issues

1. Baseline `symexec` failed on `verify_20260704_13343528290_p063_fibfib.c` with `Lack of assertions in some paths for the loop` at the `for (i = 3; i <= n; i++)` loop.
   Resolution: added a predicate-first loop invariant tracking `a = fibfib(i-3)`, `b = fibfib(i-2)`, `c = fibfib(i-1)` plus the staged range premise `fibfib_step_int_range(n@pre)`.

2. First annotation attempt failed with `cannot find the program variable next in assertion`.
   Resolution: kept `next` in scope via `has_permission(&next)` in the loop invariant and the pre-update `Assert`, and removed unnecessary post-update assertions.

3. `symexec` then reached the end of the function but warned `manual proof file not updated. file open failed or file already exists.`
   Resolution: kept the official file and filled [p063_fibfib_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260704_13343528290_p063_fibfib/p063_fibfib_proof_manual.v) manually with the 7 missing witness proofs.

4. Manual proof work:
   - `entail_wit_2` instantiated `fibfib_step_int_range`.
   - `entail_wit_3` used the library weakening lemma `store_int_undef_store_int` and an inline recurrence proof for `fibfib`.
   - `return_wit_1..4` were discharged by pure arithmetic plus computation of `fibfib 0/1/2`.

5. Final checks:
   - `symexec` succeeded to file end.
   - Dependency-ordered `coqc` succeeded for `deps/p063_fibfib.v`, `p063_fibfib_goal.v`, `p063_fibfib_proof_auto.v`, `p063_fibfib_proof_manual.v`, and `p063_fibfib_goal_check.v`.
   - `p063_fibfib_proof_manual.v` contains only witness lemmas and no `Admitted` / extra `Axiom`.
   - Case-local `.tmp` contents and `.aux` files were removed.

Final Result: Success
