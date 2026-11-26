## Issues

1. `p049_modp_goal.v` initially failed to compile because the annotation imported `coins_49`, but the staged bare dep in `deps/` was named `p049_modp.v`. Switching the C annotation directly to `p049_modp` exposed a second issue: the runner load-path made bare module `p049_modp` ambiguous with another workspace. Final fix:
   - keep the annotation/manual import name as `coins_49`
   - add local wrapper file `SeparationLogic/examples/CAV/verify_20260705_20292622530_p049_modp/coins_49.v` with the staged spec content
   - rerun symexec so generated files import the unique local module name

2. Manual VC proofs were not modulo-based in Coq terms; the generated arithmetic used `Z.rem`, while the staged spec used `mod`. Fixes in `p049_modp_proof_manual.v`:
   - use `Z.rem_bound_pos` for loop invariant range facts
   - use `Z.mul_rem_idemp_l` and `Z.pow_add_r` for the loop-step arithmetic witness
   - use `Z.rem_mod_nonneg` at return to bridge generated `Z.rem` facts to the spec's `mod`

## References Read

- `../skills/verify/SKILL.md`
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
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `.agents/skills/verification-orchestrator/docs/forbidden_lemma.md`
- `SeparationLogic/examples/QCP_demos_LLM/bst_insert_rec_proof_manual.v`
