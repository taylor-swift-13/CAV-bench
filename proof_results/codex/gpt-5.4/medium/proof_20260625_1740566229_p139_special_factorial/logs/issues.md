## Issues

- Symexec status:
  Ran exactly once from `QualifiedCProgramming/` with the provided command. It succeeded and generated `p139_special_factorial_goal.v`, `p139_special_factorial_proof_auto.v`, `p139_special_factorial_proof_manual.v`, and `p139_special_factorial_goal_check.v`.
- Manual proof gaps:
  The generated [p139_special_factorial_proof_manual.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/proof_20260625_1740566229_p139_special_factorial/p139_special_factorial_proof_manual.v) contained five `Admitted` witness proofs:
  `safety_wit_4`, `safety_wit_5`, `entail_wit_1`, `entail_wit_2`, `return_wit_1`.
- Resolution:
  Replaced all five `Admitted` proofs with real proofs only in `p139_special_factorial_proof_manual.v`.
  The arithmetic witnesses were discharged by `pre_process`/`entailer!` plus bounded case analysis on `i` using the staged annotation fact `1 <= n <= 8`.
  The return witness was discharged by unfolding `problem_139_spec` and rewriting `i - 1 = n_pre` from the loop exit facts.
- Final-check notes:
  `deps/p139_special_factorial.v`, `p139_special_factorial_goal.v`, `p139_special_factorial_proof_auto.v`, `p139_special_factorial_proof_manual.v`, and `p139_special_factorial_goal_check.v` all compiled successfully in order.
  `p139_special_factorial_proof_manual.v` has no remaining `Admitted` or `Axiom` matches.
  No `common_case_formal_lib` file exists in this active case, so the hand-written file audit scope was the manual proof only.
- Cleanup:
  Case-local `.aux` files and the manual scratch under `SeparationLogic/examples/CAV/proof_20260625_1740566229_p139_special_factorial/.tmp/` were removed.
  `logs/.tmp/` contains synthetic sandbox mount directories (`codex-bwrap-synthetic-mount-targets-*`, `.agents`, `.codex`) that are recreated by the tool environment and are not part of the case proof artifacts.

Final Result: Success
