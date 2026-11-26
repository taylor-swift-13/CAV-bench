# Issues

## 1. Manual VC holes in `p085_add_proof_manual.v`

- Symptom: `p085_add_proof_manual.v` contained `Admitted` for `p085_add_safety_wit_14`, `p085_add_entail_wit_1`, `p085_add_entail_wit_2_1`, `p085_add_entail_wit_2_2`, and `p085_add_return_wit_1`.
- Resolution: replaced all five holes with concrete proofs using `pre_process`, arithmetic reasoning, and direct unfolding of `sum_even_at_odd_upto`.

## 2. Case-local Coq loadpath mismatch in the root-level compile commands

- Symptom: running the root-level `coqc` commands exactly as listed failed to resolve `p085_add` / `p085_add_goal`.
- Root cause: this case compiles correctly when the case directory is treated as the `SimpleC.EE.CAV.proof_20260624_20444015035_p085_add` package root and `deps/p085_add.v` is compiled under that case namespace.
- Resolution used for final check:
  - compile `deps/p085_add.v` from `.../proof_20260624_20444015035_p085_add/deps` with the case-local namespace for `deps`
  - compile `p085_add_goal.v`, `p085_add_proof_auto.v`, `p085_add_proof_manual.v`, and `p085_add_goal_check.v` from `.../proof_20260624_20444015035_p085_add` with `-R ../.. SimpleC.EE`

## References read

- `../skills/verify/SKILL.md`
- `../skills/verify/MODE_PROOF_ONLY.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/vc-proving/docs/use-notes.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_proof_manual.v`
