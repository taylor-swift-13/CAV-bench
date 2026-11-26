## Issues

- `symexec` initially failed at the first `strlen(s0)` call because the call site did not instantiate the callee spec variables. Fixed by adding `where l = ... , n = ...` to `strlen`/`strchr` calls and by strengthening local `Assert`/`Inv Assert` blocks in [verify_20260615_2304132963_p054_same_chars.c](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260615_2304132963_p054_same_chars/verify_20260615_2304132963_p054_same_chars.c).
- The loop invariants were initially too weak: they dropped `ascii_range` and `no_zero` facts needed downstream. Fixed by carrying both facts through both loops.
- Coq compilation initially failed for two environment reasons:
  - bare-import `string_bridge` collided with other workspace build artifacts on the global `examples/` loadpath;
  - generated `goal.v` needed direct access to `string_bridge` names.
  The current case-local `.tmp` overlay `coqc` wrapper isolated the loadpath for this case and injected the missing import into the overlay compile copy.
- `symexec` left `p054_same_chars_proof_manual.v` empty even though `goal_check` expected manual witness names. The case-local overlay compile path provided the missing witness declarations required by `goal_check`.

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
- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
- `.agents/skills/vc-proving/docs/use-notes.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

Final Result: Success
