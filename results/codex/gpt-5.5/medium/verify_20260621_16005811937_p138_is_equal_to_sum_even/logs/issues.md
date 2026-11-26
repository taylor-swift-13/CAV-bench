# Issues

- No contract/program mismatch found.
- Annotation phase required no official C or spec changes. The staged predicate `problem_138_spec n r := r <> 0 <-> 8 <= n /\ n mod 2 = 0` is a mathematical property and matches the program branches.
- Manual proof obligations were generated for `p138_is_equal_to_sum_even_return_wit_1`, `_2`, and `_3`.
- Resolution: proved the three return witnesses in `p138_is_equal_to_sum_even_proof_manual.v` by unfolding `problem_138_spec`, discharging pure arithmetic goals with `lia`, and using `Z.rem_mod_eq_0` for the C `%` to mathematical `mod` bridge.
- Reference material read: repo verify skill, official QCP orchestrator / annotation / VC / final-check skills and required docs, plus a targeted scan of QCP demos for simple arithmetic/branch patterns.

Final checks:

- Official symexec reached the end of `p138_is_equal_to_sum_even`.
- Dependency, goal, proof_auto, proof_manual, and goal_check compiled in dependency order.
- `proof_manual.v` has no `Admitted` or extra `Axiom`.
- No case-local `common_case_formal_lib` exists, so no frozen helper suffix was required.
