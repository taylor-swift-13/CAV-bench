# Issues

## Blocking issue: staged source is not parseable by QCP symexec

- Stage: `symexec`
- Command:
  ```bash
  linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_03510714510_p019_sort_numbers/p019_sort_numbers_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_03510714510_p019_sort_numbers/p019_sort_numbers_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_03510714510_p019_sort_numbers/p019_sort_numbers_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_03510714510_p019_sort_numbers -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_03510714510_p019_sort_numbers/verify_20260713_03510714510_p019_sort_numbers.c --no-exec-info
  ```
- Error:
  ```text
  Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_03510714510_p019_sort_numbers/verify_20260713_03510714510_p019_sort_numbers.c
  fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_03510714510_p019_sort_numbers/verify_20260713_03510714510_p019_sort_numbers.c:1:9
  ```
- Location: `QCP_examples/CAV/verify_20260713_03510714510_p019_sort_numbers/verify_20260713_03510714510_p019_sort_numbers.c:1`
- Root cause:
  The staged active C file begins with system includes of the form `#include <...>`. This QCP `symexec` parser expects `#include` to be followed by a string literal, so it fails before any annotation, VC generation, or proof work can start.
- Why this was not locally repairable:
  The current case directory also contains `SeparationLogic/examples/CAV/verify_20260713_03510714510_p019_sort_numbers/run_audit.sh`, whose source-integrity check requires the executable C, after stripping annotations/comments, to remain exactly the staged source, including the angle-bracket include form. Rewriting the includes to quoted includes would change the staged executable source and violate the case audit boundary.
- Contract status:
  This is not a `contract_program_mismatch_blocker`. The function contract was not shown inconsistent with program semantics; the blocker occurs before symbolic execution can parse the staged source.
- Files changed in response:
  Only `logs/issues.md` and `logs/metrics.md`.
- Reference material read:
  `../skills/verify/SKILL.md`
  `.agents/skills/verification-orchestrator/SKILL.md`
  `.agents/skills/annotation-filling/SKILL.md`
  `.agents/skills/annotation-checking/SKILL.md`
  `.agents/skills/vc-checking/SKILL.md`
  `.agents/skills/group-worker-proving/SKILL.md`
  `.agents/skills/final-check/SKILL.md`
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/annotation-filling/docs/annotation-guide.md`
  `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  `.agents/skills/annotation-filling/docs/array-string-guide.md`
  `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
  `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  `.agents/skills/group-worker-proving/docs/reference-cases.md`
  `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/final-check/docs/final-check-guide.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03510714510_p019_sort_numbers/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03510714510_p019_sort_numbers/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03510714510_p019_sort_numbers/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03510714510_p019_sort_numbers/logs/agent_last_message_20260713_035107.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
