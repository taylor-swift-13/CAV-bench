# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `missing staged bare spec dep: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260616_20081410197_p025_factorize/deps/p025_factorize.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_20081410197_p025_factorize/logs/agent_last_message_20260616_200814.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_20081410197_p025_factorize/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260616_20081410197_p025_factorize/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_20081410197_p025_factorize/logs/agent_last_message_20260616_200814.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
