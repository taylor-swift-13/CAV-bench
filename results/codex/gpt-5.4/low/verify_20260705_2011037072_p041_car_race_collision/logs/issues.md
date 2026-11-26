## Issues

1. Generated Coq files imported `coins_41`, but the staged read-only dep only provided `deps/p041_car_race_collision.v`. This caused `p041_car_race_collision_goal.v` to fail with `Cannot find a physical path bound to logical path coins_41`.
   Resolution: added [coins_41.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_2011037072_p041_car_race_collision/coins_41.v) in the active case Coq directory with a minimal `problem_41_spec_z` bridge consistent with the staged square spec, then compiled it under the case `examples -> SimpleC.EE` load-path.

2. Generated manual proof contained `Abort`/`Admitted` stubs for two safety split goals and one return split goal.
   Resolution: replaced them in [p041_car_race_collision_proof_manual.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_2011037072_p041_car_race_collision/p041_car_race_collision_proof_manual.v) with direct proofs; the return proof uses the new `problem_41_spec_z` bridge and discharges the residual `emp` branch explicitly.

3. Cleanup removed all case `.aux` files, but `logs/.tmp` could not be fully deleted because it contains busy synthetic mount entries:
   - `logs/.tmp/.agents`
   - `logs/.tmp/.codex`
   - `logs/.tmp/codex-bwrap-synthetic-mount-targets-1000/*`
   These are environment mount artifacts rather than case proof artifacts; regular generated files and `.aux` files for this case are clean.

Referenced examples/docs read during repair:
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
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/use-notes.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
