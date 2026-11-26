## Issues

1. `symexec` initially failed at the `strlen(num)` call because the call site did not bind caller-side `l, m` to callee-side `With l n`.
   Fix:
   added `/*@ where l = l, n = m */` to the `strlen` call and added a prefix-count loop invariant for `p078_hex_key`.

2. The generated manual burden was not empty.
   Details:
   `goal_check.v` first failed on missing `proof_of_p078_hex_key_safety_wit_9`, and the full missing manual set was:
   `proof_of_p078_hex_key_safety_wit_{9,11,13,15,17,19}`,
   `proof_of_p078_hex_key_entail_wit_1`,
   `proof_of_p078_hex_key_entail_wit_2_{1,2,3,4,5,6,7}`,
   `proof_of_p078_hex_key_return_wit_1`.
   Fix:
   discharged all of them in `p078_hex_key_proof_manual.v`.

3. `goal_check.v` later failed on case-local dep resolution for `p078_hex_key.v`.
   Symptom:
   Coq could not resolve `SimpleC.EE.CAV.verify_20260628_074555v_p078_hex_key.deps.p078_hex_key`.
   Fix:
   changed `p078_hex_key_goal.v` to load the staged dep via exact physical path inside the active QCP mirror, then recompiled `goal`, `proof_auto`, `proof_manual`, and `goal_check`.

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
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/use-notes.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/kmp_rel_proof_manual.v`

Final Result: Success
