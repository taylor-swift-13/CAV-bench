# Issues

## Manual VC holes

- Symptom: `p099_closest_integer_proof_manual.v` was generated with admitted manual obligations for `closest_integer_safety_wit_{1,2,4,6,9,12}` and `closest_integer_return_wit_{1,2,3,4,5}`.
- Location: `SeparationLogic/examples/CAV/verify_20260716_2334327808_p099_closest_integer/p099_closest_integer_proof_manual.v`.
- Resolution: Replaced the manual proof bodies with real proofs. Safety witnesses are discharged from `problem_99_pre_ratio` using `pre_process` and `entailer!`. Return witnesses unfold `problem_99_spec_ratio` and `round_away_99`, then case split the generated comparison booleans against the branch facts.

## Proof-script parser issue

- Symptom: an initial probe wrote `numerator_pre % denominator_pre`, which Rocq parsed as a scope delimiter.
- Resolution: used the generated notation shape `numerator_pre % ( denominator_pre )` in proof scripts.

## References Read

- Repo-level verify skill: `../skills/verify/SKILL.md`.
- QCP official skills and requested docs under `.agents/skills/`.
- Allowed proof-style examples: `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v` and `SeparationLogic/examples/QCP_demos_LLM/two_d_int_array_proof_manual.v`.

## Final Checks

- `coqc -v`: Coq 8.20.1.
- Symexec completed successfully for `closest_integer`.
- Ordered Coq chain passed: staged dep, goal, proof_auto, proof_manual, goal_check.
- Manual/spec scans found no `Admitted.`, `Abort.`, `Axiom`, or listed forbidden lemma names in `p099_closest_integer_proof_manual.v` and `deps/p099_closest_integer.v`.

Final Result: Success
