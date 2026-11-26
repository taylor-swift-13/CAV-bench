Issue: runner-staged C file is not symexec-parseable in its required integrity-preserving form.

Observed behavior:
- `bash SeparationLogic/examples/CAV/verify_20260713_07073224923_p151_double_the_difference/run_audit.sh` passes the source integrity check on the untouched staged C file.
- The same audit then fails at the prescribed `linux-binary/symexec` step.

Key error:
```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_07073224923_p151_double_the_difference/verify_20260713_07073224923_p151_double_the_difference.c:1:9
```

Relevant path:
- `QCP_examples/CAV/verify_20260713_07073224923_p151_double_the_difference/verify_20260713_07073224923_p151_double_the_difference.c`

Why this is blocking:
- The staged file is only 13 lines and begins with required system-header includes:
  - `#include <stdbool.h>`
  - `#include <stddef.h>`
  - `#include <stdlib.h>`
  - `#include <math.h>`
  - `#include <string.h>`
  - `#include <stdio.h>`
- `run_audit.sh` requires those exact executable tokens after stripping comments/QCP annotations.
- The prescribed `symexec` parser rejects angle-bracket includes at line 1, expecting a string-literal include path instead.
- Rewriting the includes to quoted form would violate the runner integrity check before verification starts.

Work attempted:
- Read required verify/QCP skill docs and allowed proof/final-check docs.
- Inspected the active case workspace contents.
- Ran the exact prescribed `symexec` command from the prompt.
- Ran the provided `run_audit.sh` to confirm the failure is reproducible on the untouched staged source.

Conclusion:
- This is a runner staging / parser compatibility blocker in the active case workspace, not an annotation, contract, VC, or proof failure that can be repaired within the permitted edit boundary.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07073224923_p151_double_the_difference/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07073224923_p151_double_the_difference/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07073224923_p151_double_the_difference/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07073224923_p151_double_the_difference/logs/agent_last_message_20260713_070732.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
