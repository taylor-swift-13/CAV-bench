# Issues

- Initial symexec/annotation gate failed because the `for` loop had no invariant: `Lack of assertions in some paths for the loop` at the loop in `verify_20260621_1125197843_p126_is_sorted.c`.
- Resolution: added predicate-first loop invariant over `sorted_no_triple_prefix(i, lv)`, preserved `IntArray::full`, and branch/post-loop assertions connecting failure/success paths to `problem_126_spec`.
- Manual VCs: seven generated entailment obligations were initially `Admitted`; all were proved in `p126_is_sorted_proof_manual.v` without helper lemmas or changes to read-only deps.
- Final checks passed: symexec, dependency-ordered `coqc` for dep/goal/proof_auto/proof_manual/goal_check, and no `Admitted` or extra `Axiom` in manual/spec scan.

Final Result: Success
