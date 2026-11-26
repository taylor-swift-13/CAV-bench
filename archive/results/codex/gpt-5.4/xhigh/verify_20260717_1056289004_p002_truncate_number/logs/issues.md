# Issues

## Issue 1: generated `%` goal uses `Z.rem`, while the staged spec is written with `Z.modulo`

- Symptom:
  `coqc` on `SeparationLogic/examples/CAV/verify_20260717_1056289004_p002_truncate_number/p002_truncate_number_proof_manual.v` failed with:
  `Unable to unify "numerator_pre mod denominator_pre" with "numerator_pre % denominator_pre".`
- Location:
  `SeparationLogic/examples/CAV/verify_20260717_1056289004_p002_truncate_number/p002_truncate_number_proof_manual.v`
- Cause:
  `problem_2_spec_z` in `deps/p002_truncate_number.v` uses `Z.modulo`, while the generated witness statement uses `%`/`Z.rem`.
- Resolution:
  In the split goal proof, rewrite `%` to `Z.modulo` with `Z.rem_mod_nonneg` under the case preconditions `0 <= numerator_pre` and `0 < denominator_pre`, then discharge the range bound with `Z.mod_pos_bound`.

## Issue 2: top-level witness proof needed an explicit pure-goal handoff

- Symptom:
  `proof_of_truncate_number_return_wit_1` remained incomplete after `entailer!`.
- Location:
  `SeparationLogic/examples/CAV/verify_20260717_1056289004_p002_truncate_number/p002_truncate_number_proof_manual.v`
- Resolution:
  Keep the left branch, run `pre_process`, use `entailer!` to remove the separation-logic shell, then apply `proof_of_truncate_number_return_wit_1_split_goal_1`.

## Reference paths read

- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/gcd.c`
- `../skills/verify/SKILL.md`
- `QualifiedCProgramming/.agents/skills/verification-orchestrator/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-checking/SKILL.md`
- `QualifiedCProgramming/.agents/skills/vc-checking/SKILL.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/SKILL.md`
- `QualifiedCProgramming/.agents/skills/final-check/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/annotation-guide.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/array-string-guide.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/reference-cases.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/final-check/docs/final-check-guide.md`
- `QualifiedCProgramming/.agents/skills/verification-orchestrator/docs/phase-handoff-report.md`
- `QualifiedCProgramming/.agents/skills/verification-orchestrator/docs/forbidden-lemma.md`

Final Result: Success
