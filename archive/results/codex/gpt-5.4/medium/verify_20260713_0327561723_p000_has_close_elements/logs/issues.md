# Issues

## Toolchain parse blocker on pristine staged source

- Symptom:
  The required `linux-binary/symexec` command fails before any annotation or VC generation.
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0327561723_p000_has_close_elements/p000_has_close_elements_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0327561723_p000_has_close_elements/p000_has_close_elements_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0327561723_p000_has_close_elements/p000_has_close_elements_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0327561723_p000_has_close_elements -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0327561723_p000_has_close_elements/verify_20260713_0327561723_p000_has_close_elements.c --no-exec-info`
- Error:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0327561723_p000_has_close_elements/verify_20260713_0327561723_p000_has_close_elements.c:1:9`
- Source state at failure:
  The active C file was restored to the pristine staged executable text. `run_audit.sh` for this case also fixes `expected_contracts = []`, so function contracts cannot be added, and the executable source cannot be changed after stripping comments/QCP annotations.
- Relevant file:
  `QCP_examples/CAV/verify_20260713_0327561723_p000_has_close_elements/verify_20260713_0327561723_p000_has_close_elements.c`
- Interpretation:
  The failure occurs at the first system include token `<` in `#include <stdbool.h>`, before any case-specific annotation, symexec state, VC generation, or proof work. This is a toolchain/input-compatibility blocker on the staged source, not a proved `contract_program_mismatch_blocker`.
- References read:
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
  `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  `.agents/skills/final-check/docs/final-check-guide.md`
  `tutorial/T1-2 用断言标注辅助验证.md`
  `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
  `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
  `QCP_examples/QCP_demos_LLM/simple_arith/delta.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0327561723_p000_has_close_elements/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0327561723_p000_has_close_elements/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0327561723_p000_has_close_elements/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0327561723_p000_has_close_elements/logs/agent_last_message_20260713_032756.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
