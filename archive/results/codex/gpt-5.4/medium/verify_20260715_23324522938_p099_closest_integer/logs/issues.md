# Issues

1. Generated `p099_closest_integer_proof_manual.v` contained `Abort`/`Admitted` stubs for manual safety and return witnesses.
   Resolution: replaced the stubs with direct arithmetic proofs over `problem_99_pre_ratio` and branch-by-branch proofs for `round_away_99`.

2. Safety witness proof shape required two different tactics depending on the generated goal form.
   Details: some split goals stayed as separation-logic entailments after `pre_process` and needed `entailer!` before `lia`; other combined witness branches reduced to semantic pure goals and were proved by `change ...` plus arithmetic.

3. Return witness proofs initially failed because the target theorem aliases were not unfolded and `%`/`÷` notation was brittle inside proof scripts.
   Resolution: unfolded each `closest_integer_return_wit_*_split_goal_1` alias explicitly and used `Z.rem`/`Z.quot` with `destruct ... eqn:` on the generated boolean tests.

4. Final verification status.
   `symexec` succeeded.
   Dependency-ordered `coqc` succeeded for `deps/p099_closest_integer.v`, `p099_closest_integer_goal.v`, `p099_closest_integer_proof_auto.v`, `p099_closest_integer_proof_manual.v`, and `p099_closest_integer_goal_check.v`.
   `rg` found no `Admitted.`, `Abort.`, or `Axiom` in `p099_closest_integer_proof_manual.v` or `deps/p099_closest_integer.v`.

Final Result: Success
