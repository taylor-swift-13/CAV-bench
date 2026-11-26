## issues

- gate: contract_program_mismatch_blocker
- status: confirmed
- failing_phase: final-check / goal_check readiness
- key_paths:
  - `QCP_examples/CAV/verify_20260616_11591526466_p104_unique_digits/verify_20260616_11591526466_p104_unique_digits.c`
  - `SeparationLogic/examples/CAV/verify_20260616_11591526466_p104_unique_digits/deps/p104_unique_digits.v`
  - `SeparationLogic/examples/CAV/verify_20260616_11591526466_p104_unique_digits/p104_unique_digits_goal.v`
- observed_symptom:
  - `symexec` succeeds after adding loop invariants.
  - `goal_check` cannot be completed because the generated return witness requires `problem_104_spec input_l output_l`.
- contract_conflict:
  - The postcondition in the C file requires `problem_104_spec(input_l, output_l)`.
  - In [p104_unique_digits.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260616_11591526466_p104_unique_digits/deps/p104_unique_digits.v:186), `problem_104_spec` includes `NoDup output`.
  - The implementation in [verify_20260616_11591526466_p104_unique_digits.c](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260616_11591526466_p104_unique_digits/verify_20260616_11591526466_p104_unique_digits.c:116) only filters elements with odd digits and then sorts them. It never removes duplicates.
  - The generated return VC in [p104_unique_digits_goal.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260616_11591526466_p104_unique_digits/p104_unique_digits_goal.v:917) therefore asks for a property stronger than the program semantics.
- concrete_counterexample:
  - Take `input_l = [11; 11]`.
  - `problem_104_pre input_l` holds because both elements are positive and `< INT_MAX`.
  - `has_only_odd_digits_int(11)` returns nonzero for both elements, so the program writes both `11`s into the output buffer and `sort_int_array` preserves multiplicity.
  - The resulting logical output is `[11; 11]`, which is sorted but not `NoDup`.
  - Therefore `problem_104_spec input_l output_l` is false for the actual program result.
- why_not_fixable_here:
  - Repo rules forbid changing the executable C semantics.
  - Repo rules and the case audit forbid changing the staged deps spec/contract.
  - No annotation strengthening or manual proof can make a non-deduplicating program satisfy a `NoDup` postcondition for all allowed inputs.
- related_command_results:
  - `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260616_11591526466_p104_unique_digits/verify_20260616_11591526466_p104_unique_digits.c --no-exec-info`: success after annotation fix.
  - dependency-ordered `coqc` on deps, goal, proof_auto, proof_manual: success.
  - dependency-ordered `coqc` on `p104_unique_digits_goal_check.v`: failed before proof completion because required VC fields remain unsatisfied, and the remaining main return obligation is semantically blocked by the spec mismatch above.

Final Result: Fail
