Case: `p157_right_angle_triangle`

Issue 1: generated target files were absent at start
- Symptom: `p157_right_angle_triangle_goal.v`, `p157_right_angle_triangle_proof_auto.v`, `p157_right_angle_triangle_proof_manual.v`, and `p157_right_angle_triangle_goal_check.v` were not present in the active Coq mirror before the required proof run.
- Resolution: ran the prompt-specified `linux-binary/symexec ... --no-exec-info` command exactly once from `QualifiedCProgramming/`, which generated the target files successfully.

Issue 2: first proof compile attempt used the wrong dependency timing
- Symptom: `proof_auto.v`, `proof_manual.v`, and `goal_check.v` initially failed because `p157_right_angle_triangle_goal.v` had not finished compiling when those commands were started.
- Resolution: reran the Coq chain in the required dependency order: `deps -> goal -> proof_auto -> proof_manual -> goal_check`.

Issue 3: top-level return witness proofs needed separation-logic finishing steps
- Symptom: the first `proof_manual.v` attempt tried to reuse the generated split-goal lemmas directly after `pre_process`, but the remaining goal was `emp |-- ... && emp`.
- Resolution: completed each top-level witness proof with `pre_process; entailer!; ...` and discharged the pure spec obligations by unfolding `problem_157_spec_z` and `right_triangle_z`.

References read during this run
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
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/max3_proof_manual.v`

No contract_program_mismatch_blocker was found.
