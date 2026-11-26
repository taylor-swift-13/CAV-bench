# Issues

## Issue 1: target Coq files were not present before the first verification pass

- Symptom: the active Coq directory initially contained only `deps/p157_right_angle_triangle.v` and `run_audit.sh`.
- Resolution: ran the runner-specified `linux-binary/symexec` command from `QualifiedCProgramming/` to generate `p157_right_angle_triangle_goal.v`, `p157_right_angle_triangle_proof_auto.v`, `p157_right_angle_triangle_proof_manual.v`, and `p157_right_angle_triangle_goal_check.v`.

## Issue 2: first manual proof attempt applied the split-goal lemma too early

- Symptom: compiling `p157_right_angle_triangle_proof_manual.v` failed with
  `Unable to unify "right_angle_triangle_return_wit_1_split_goal_1" with "emp |-- “ problem_157_spec_z a_pre b_pre c_pre 0 ” && emp"`.
- Cause: the proof tried to apply the pure split-goal lemma before discharging the surrounding separation entailment.
- Resolution: changed each main return proof to `left; pre_process; entailer!; ...`, then applied the corresponding pure split-goal lemma.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/group-worker-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-guide.md`
- `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `.agents/skills/annotation-filling/docs/array-string-guide.md`
- `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/test_prime.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_proof_manual.v`
- `tutorial/T3-4 条件分支语句与控制流相关的符号执行.md`

Final Result: Success
