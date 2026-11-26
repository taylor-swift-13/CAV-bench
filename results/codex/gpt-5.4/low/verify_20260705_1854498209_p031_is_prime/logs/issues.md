## Issues

1. `p031_is_prime_goal.v` initially failed to compile because the staged case imported `coins_31`, but the read-only staged dep for this workspace was only `deps/p031_is_prime.v`.
   Resolution: kept the contract predicate name `problem_31_spec_z` in the case C file, switched the C-side Coq import to a case-local wrapper module `SimpleC.EE.CAV.verify_20260705_1854498209_p031_is_prime.coins_31`, and added [coins_31.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_1854498209_p031_is_prime/coins_31.v) to define the `Z`-level spec used by the generated VCs.

2. `p031_is_prime_proof_manual.v` initially contained `Abort` / `Admitted` stubs for the loop-bound, invariant-strengthening, and return witnesses.
   Resolution: replaced those stubs with real proofs in [p031_is_prime_proof_manual.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_1854498209_p031_is_prime/p031_is_prime_proof_manual.v), using arithmetic and case-local helper lemmas in `coins_31.v`.

3. Recompilation exposed stale Coq assumptions after changing `coins_31.v`.
   Resolution: rebuilt `coins_31.v`, `p031_is_prime_goal.v`, `p031_is_prime_proof_auto.v`, `p031_is_prime_proof_manual.v`, and `p031_is_prime_goal_check.v` in order.

Reference reads used during the fix:
- `../skills/verify/SKILL.md`
- `.agents/skills/{verification-orchestrator,annotation-filling,annotation-checking,vc-checking,vc-proving,final-check}/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/{annotation-rules,predicate-first-annotation,common-annotation-errors}.md`
- `.agents/skills/vc-proving/docs/{separation-logic-whole-proof-tactics,refinement-proof-tactics,reference-cases,use-notes}.md`
- `.agents/skills/final-check/docs/{coq-compilation,symexec-refresh,admitted-review-and-cleanup,use-notes}.md`

Final Result: Success
