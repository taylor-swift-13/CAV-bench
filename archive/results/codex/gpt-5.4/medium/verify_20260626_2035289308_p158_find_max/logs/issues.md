# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260626_2035289308_p158_find_max/deps/p158_find_max.v differs from /home/yangfp/CAV/DLC/CAV/input/humaneval/p158_find_max.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260626_2035289308_p158_find_max/logs/agent_last_message_20260626_203528.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_2035289308_p158_find_max/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_2035289308_p158_find_max/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_2035289308_p158_find_max/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260626_2035289308_p158_find_max/logs/agent_last_message_20260626_203528.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
