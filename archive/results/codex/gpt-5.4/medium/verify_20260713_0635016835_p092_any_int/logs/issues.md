# Issues

## parser_audit_conflict

- Symptom: the required symexec command fails before annotation/proof generation.
- Command:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0635016835_p092_any_int/p092_any_int_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0635016835_p092_any_int/p092_any_int_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0635016835_p092_any_int/p092_any_int_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0635016835_p092_any_int -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0635016835_p092_any_int/verify_20260713_0635016835_p092_any_int.c --no-exec-info
```

- Error:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0635016835_p092_any_int/verify_20260713_0635016835_p092_any_int.c:1:9
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_0635016835_p092_any_int/verify_20260713_0635016835_p092_any_int.c
```

- Localized cause: the active C file starts with system-header includes using angle brackets:

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdio.h>
```

- Conflict with runner audit: `SeparationLogic/examples/CAV/verify_20260713_0635016835_p092_any_int/run_audit.sh` enforces that the executable C tokens remain exactly:

```text
# include < stdbool . h > ... # include < stdio . h > ... int he_external_round ( double x ) ;
```

- Why this blocks normal repair:
  - Keeping the executable tokens unchanged preserves the angle-bracket includes.
  - QCP `symexec` rejects those exact tokens at parse time, before any annotation or proof work can begin.
  - Rewriting them to quoted includes would violate the active case audit's executable-integrity check.

- Conclusion: this is a runner/tooling staging conflict in the active case workspace, not a manual-proof obligation and not an annotation weakness that can be repaired inside the allowed edit boundary.

- Files consulted:
  - `QCP_examples/CAV/verify_20260713_0635016835_p092_any_int/verify_20260713_0635016835_p092_any_int.c`
  - `SeparationLogic/examples/CAV/verify_20260713_0635016835_p092_any_int/run_audit.sh`
  - `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0635016835_p092_any_int/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0635016835_p092_any_int/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0635016835_p092_any_int/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0635016835_p092_any_int/logs/agent_last_message_20260713_063501.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
