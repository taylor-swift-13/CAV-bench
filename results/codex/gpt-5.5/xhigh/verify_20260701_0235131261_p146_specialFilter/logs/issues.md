# Issues

## Symexec Annotation Failure

- Symptom: initial `symexec` failed with `Lack of assertions in some paths for the loop` at `verify_20260701_0235131261_p146_specialFilter.c:44:12`.
- Cause: the original staged C had no loop invariants for the outer array scan or inner first-digit loop.
- Fix: added predicate-first annotations to the active QCP C file:
  - outer prefix-count invariant using `special_filter_prefix(i, input_l, num)`;
  - inner first-digit invariant using `first_digit_state(input_l[i], first)`;
  - bridge assertions for prefix step facts after each branch.
- Spec changes: none. The read-only staged dependency already provided `problem_146_spec`, `special_filter_prefix`, `first_digit_state`, and digit predicates.

## Manual Witness Failure

- Symptom: after symexec, `goal_check.v` failed because `proof_manual.v` was empty and lacked manual witness fields.
- Missing witnesses: `entail_wit_1`, `entail_wit_2`, `entail_wit_3`, `entail_wit_5_1`, `entail_wit_5_2`, `entail_wit_5_3`, `entail_wit_6_2`, `return_wit_1`.
- Fix: added real Rocq proofs for those eight witness lemmas in `p146_specialFilter_proof_manual.v`.
- Helper policy: no top-level helper lemmas were added. All digit and prefix facts are proved by local assertions inside witness proofs.

## References Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Final Status

- Final symexec reached the end of `p146_specialFilter`.
- Dependency-ordered `coqc` passed for deps, goal, proof_auto, proof_manual, and goal_check.
- Formal `proof_manual.v` contains only the eight witness lemmas and no `Admitted`, `Axiom`, or debug commands.

Final Result: Success
