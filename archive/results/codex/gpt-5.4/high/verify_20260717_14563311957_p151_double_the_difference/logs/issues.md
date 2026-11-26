# Issues

1. Symexec initially failed on `QCP_examples/CAV/verify_20260717_14563311957_p151_double_the_difference/verify_20260717_14563311957_p151_double_the_difference.c:26` with `Lack of assertions in some paths for the loop!`.
   Fix: added a loop invariant over `problem_151_prefix_z(input, i, sum)` plus `@pre` preservation facts and an in-loop binding assertion `x == Znth(i, input, 0)`.

2. Generated `p151_double_the_difference_proof_auto.v` did not provide all required witnesses, and `p151_double_the_difference_goal_check.v` first failed because `proof_of_double_the_difference_safety_wit_7` was missing.
   Fix: filled `SeparationLogic/examples/CAV/verify_20260717_14563311957_p151_double_the_difference/p151_double_the_difference_proof_manual.v` with the remaining safety / entail / return witness proofs.

3. Manual proof debugging required aligning branch reasoning with C remainder semantics.
   Fix: used `Zrem_odd` for `% 2` branch facts, and split the prefix-extension inductions into two shapes:
   odd-contribution branches use `rewrite <- Z.add_assoc; rewrite IH`;
   zero-contribution branches use `rewrite IH`.

References read during repair:
- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/verification-orchestrator/docs/phase-handoff-report.md`
- `.agents/skills/verification-orchestrator/docs/forbidden-lemma.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-filling/docs/annotation-guide.md`
- `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `.agents/skills/annotation-filling/docs/array-string-guide.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-checking/docs/vc-checking-guide.md`
- `.agents/skills/vc-checking/docs/natural-language-analysis.md`
- `.agents/skills/group-worker-proving/SKILL.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

Final Result: Success
