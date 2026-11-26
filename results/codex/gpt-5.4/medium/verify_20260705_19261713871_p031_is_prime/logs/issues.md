## Issue 1: generated Coq imported missing `coins_31`

- Symptom: `p031_is_prime_goal.v` failed to compile with `Cannot find a physical path bound to logical path ...coins_31`.
- Cause: the staged case had `Ensure problem_31_spec_z(...)`, but the active Coq mirror did not contain the case-local adapter file that the generated goal expected.
- Fix: added [coins_31.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_19261713871_p031_is_prime/coins_31.v:1) in the active Coq directory, and updated the C annotation import in [verify_20260705_19261713871_p031_is_prime.c](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260705_19261713871_p031_is_prime/verify_20260705_19261713871_p031_is_prime.c:20) to `SimpleC.EE.CAV.verify_20260705_19261713871_p031_is_prime.coins_31`.

## Issue 2: mod semantics mismatch in spec bridge

- Symptom: return-case manual proofs got stuck because VC hypotheses used `%`/`Z.rem`, while the first `coins_31.v` draft used `Z.modulo`.
- Cause: the generated VC and the helper spec were using different remainder operators.
- Fix: rewrote `problem_31_spec_z` and helper lemmas in [coins_31.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_19261713871_p031_is_prime/coins_31.v:6) to use `Z.rem`, matching the VC.

## Issue 3: manual obligations in `p031_is_prime_proof_manual.v`

- Symptom: 5 manual witnesses were left as `Admitted`.
- Fix: discharged all remaining obligations in [p031_is_prime_proof_manual.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_19261713871_p031_is_prime/p031_is_prime_proof_manual.v:24) using pure arithmetic, invariant preservation, and the helper lemmas from `coins_31.v`.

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
- `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `.agents/skills/verification-orchestrator/docs/forbidden_lemma.md`
- `tutorial/T3-assertion-and-invariant.md`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

Final Result: Success
