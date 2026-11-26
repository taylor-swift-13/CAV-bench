# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260629_03073017018_p087_get_row/deps/p087_get_row.v differs from /home/yangfp/CAV/DLC/CAV/input/humaneval/p087_get_row.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_03073017018_p087_get_row/logs/agent_last_message_20260629_030730.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_03073017018_p087_get_row/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_03073017018_p087_get_row/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_03073017018_p087_get_row/logs/agent_last_message_20260629_030730.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
