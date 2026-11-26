# Issues

## source_parser_mismatch_blocker

- Scope: `QCP_examples/CAV/verify_20260713_04305725407_p032_find_zero/verify_20260713_04305725407_p032_find_zero.c`
- Source integrity audit in `SeparationLogic/examples/CAV/verify_20260713_04305725407_p032_find_zero/run_audit.sh` requires the executable token stream to remain exactly:
  `#include <stdbool.h>`
  `#include <stddef.h>`
  `#include <stdlib.h>`
  `#include <math.h>`
  `#include <string.h>`
  `#include <stdio.h>`
  `#include "verification_stdlib.h"`
  `#include "verification_list.h"`
  `double he_external_pow(double x, double y);`
- Attempted canonical symexec command from the runner prompt:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_04305725407_p032_find_zero/p032_find_zero_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_04305725407_p032_find_zero/p032_find_zero_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_04305725407_p032_find_zero/p032_find_zero_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_04305725407_p032_find_zero -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_04305725407_p032_find_zero/verify_20260713_04305725407_p032_find_zero.c --no-exec-info`
- Symexec failure:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in ...verify_20260713_04305725407_p032_find_zero.c:1:9`
- Diagnosis:
  QCP's parser rejects `#include <...>` at line 1 and expects a string-literal include. Official in-scope QCP examples and tutorials use quoted includes such as `#include "verification_stdlib.h"`.
- Why this cannot be repaired within the allowed workflow:
  The only source edit that would make the parser accept line 1 is changing the preserved executable token stream, for example rewriting angle-bracket includes to quoted includes.
  The runner audit explicitly forbids any executable-token change after stripping comments/QCP annotations.
  Therefore the case is blocked before annotation, VC generation, or proof work can begin.
- Contract status:
  No contract/program semantic mismatch was reached. The blocker is earlier: preserved source text is not accepted by the fixed QCP parser under the mandated command.

Final Result: Fail

## Agent Protocol Violation

- Reason: `agent_declared_fail_without_contract_program_mismatch_blocker`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04305725407_p032_find_zero/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04305725407_p032_find_zero/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04305725407_p032_find_zero/logs/audit_check_coqc.log`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04305725407_p032_find_zero/logs/agent_last_message_20260713_043057.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
