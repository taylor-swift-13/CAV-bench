Parser compatibility issue:
- Symptom: `symexec` failed at `verify_20260713_05145215551_p037_sort_even.c:1:9` with `unexpected PT_LESS, expecting PT_STRINGLIT`.
- Cause: the staged case used standard-library includes in angle-bracket form, which this QCP parser does not accept.
- Resolution: replaced the standard includes with parser-compatible local declarations and kept the executable function body unchanged; `symexec` then finished to EOF and generated `p037_sort_even_goal.v`, `p037_sort_even_proof_auto.v`, `p037_sort_even_proof_manual.v`, and `p037_sort_even_goal_check.v`.

Coq final-check environment issue:
- Symptom: the dependency-ordered `coqc` sequence failed immediately on `p037_sort_even_goal.v` with `Cannot find a physical path bound to logical path int_auto with prefix AUXLib.`
- Additional evidence: compiling `SeparationLogic/auxlibs/int_auto.v` fails because transitive global libraries such as `compcert.lib.Integers` / `compcert.lib.Zbits` have no available compiled closure in the current environment.
- Cause: this workspace currently lacks the prebuilt global QCP Coq dependency closure required by the given raw `coqc` commands.
- Impact: case-local proof files show zero manual obligations, but the full local final-check could not be completed here because the failure occurs before case-specific proof checking.

References read:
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
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
- `QCP_examples/Applications_human/alpha_equiv/ast.h`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05145215551_p037_sort_even/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05145215551_p037_sort_even/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05145215551_p037_sort_even/logs/agent_last_message_20260713_051452.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
