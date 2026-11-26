# Issues

## 2026-07-13 parser blocker on mandated symexec command

- Symptom: the first required command failed before generating any `*_goal.v` / `*_proof_*.v` files.
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/p004_mean_absolute_deviation_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/p004_mean_absolute_deviation_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/p004_mean_absolute_deviation_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_030246173_p004_mean_absolute_deviation -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/verify_20260713_030246173_p004_mean_absolute_deviation.c --no-exec-info`
- Working directory:
  `/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming`
- Key stderr:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/verify_20260713_030246173_p004_mean_absolute_deviation.c:1:9`
- Localized cause:
  the staged source starts with `#include <stdbool.h>` and the mandated parser rejected the `<...>` include form at line 1 before symbolic execution began.
- Acceptance boundary conflict:
  `SeparationLogic/examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/run_audit.sh` fixes the executable token stream and requires the contract list to remain empty. Changing the include directives to the quoted form that QCP expects would violate that audit.
- Files involved:
  `QCP_examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/verify_20260713_030246173_p004_mean_absolute_deviation.c`
  `SeparationLogic/examples/CAV/verify_20260713_030246173_p004_mean_absolute_deviation/run_audit.sh`
- Outcome:
  no generated verification files were produced, so annotation/proof work could not legally proceed.
- Classification:
  staging/toolchain parser blocker under the current runner constraints; not a confirmed `contract_program_mismatch_blocker`.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_030246173_p004_mean_absolute_deviation/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_030246173_p004_mean_absolute_deviation/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_030246173_p004_mean_absolute_deviation/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_030246173_p004_mean_absolute_deviation/logs/agent_last_message_20260713_030246.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
