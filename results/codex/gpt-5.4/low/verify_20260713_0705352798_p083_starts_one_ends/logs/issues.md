# Issues

- Blocking issue: local `linux-binary/symexec` rejects the required original source file `QCP_examples/CAV/verify_20260713_0705352798_p083_starts_one_ends/verify_20260713_0705352798_p083_starts_one_ends.c` when it contains the runner-required system includes and empty contract.
- Evidence: running the exact runner symexec command on the original source fails with `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT` at line 1 character 9, i.e. on `#include <stdbool.h>`.
- Constraint conflict: `SeparationLogic/examples/CAV/verify_20260713_0705352798_p083_starts_one_ends/run_audit.sh` requires the final executable C to remain byte-equivalent modulo comments/QCP annotations to the original source and requires `expected_contracts = []`, so replacing angle-bracket includes or adding a function contract is rejected by the workspace audit.
- Attempted workaround and result: converting the system includes to parser-accepted form and adding a minimal arithmetic contract allows symexec to generate Coq files locally, but that state violates the workspace audit and therefore cannot be kept as the final mirror state.
- Impact: under the current local toolchain, this case cannot be advanced to a runner-acceptable state without violating either the parser requirement or the runner's source-integrity requirement.
- Reference reads used: `../skills/verify/SKILL.md`, `.agents/skills/{verification-orchestrator,annotation-filling,annotation-checking,vc-checking,group-worker-proving,final-check}/SKILL.md`, related docs requested in the prompt, `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`, `QCP_examples/QCP_demos_LLM/simple_arith/Always_pos.c`, current case source and active case `run_audit.sh`.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0705352798_p083_starts_one_ends/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0705352798_p083_starts_one_ends/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0705352798_p083_starts_one_ends/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0705352798_p083_starts_one_ends/logs/agent_last_message_20260713_070535.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
