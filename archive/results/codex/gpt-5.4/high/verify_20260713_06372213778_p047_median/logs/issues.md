# Issues

## 1. QCP parser rejects the immutable executable source before annotation/proof starts

- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_06372213778_p047_median/p047_median_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_06372213778_p047_median/p047_median_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_06372213778_p047_median/p047_median_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_06372213778_p047_median -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_06372213778_p047_median/verify_20260713_06372213778_p047_median.c --no-exec-info`
- CWD: `QualifiedCProgramming`
- Failure:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_06372213778_p047_median/verify_20260713_06372213778_p047_median.c:1:9`
- The parser stops at the first system-header include:
  `#include <stdbool.h>`

## 2. The runner audit forbids the only syntactic repair that would let QCP continue parsing

- Read file:
  `SeparationLogic/examples/CAV/verify_20260713_06372213778_p047_median/run_audit.sh`
- The audit script hard-codes:
  - `expected_executable`: the executable token stream must still contain the original angle-bracket includes and the original `qsort`/`float` program text.
  - `expected_contracts = []`: no function contract may be added.
- Therefore:
  - Replacing `#include <...>` with `#include "..."` would violate source integrity.
  - Removing unsupported system includes would violate source integrity.
  - Adding a verification-only function contract would violate the audit's empty-contract requirement.

## 3. Relevant capability search findings

- Narrow search for `qsort` in allowed QCP examples/libs found no reusable verified `qsort` usage outside this active case.
- Narrow search for `FloatArray`, `DoubleArray`, or other `float`/`double` verification support in allowed QCP examples/libs found no hits.
- These searches do not prove impossibility by themselves, but they reinforce that the case is blocked before ordinary annotation/proof work.

## 4. Current blocker classification

- This is a tool/program syntax incompatibility blocker:
  - the immutable executable C required by the audit is not accepted by the current QCP parser;
  - the runner audit forbids changing that executable into a parser-accepted form.
- This is not a proof-side issue and not an annotation gap that can be repaired inside the allowed edit boundary.

Final Result: Fail

## Agent Protocol Violation

- Reason: `agent_declared_fail_without_contract_program_mismatch_blocker`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06372213778_p047_median/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06372213778_p047_median/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06372213778_p047_median/logs/audit_check_coqc.log`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06372213778_p047_median/logs/agent_last_message_20260713_063722.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
