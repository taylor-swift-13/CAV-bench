# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260621_14490010411_p089_encrypt/deps/p089_encrypt.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p089_encrypt.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260621_14490010411_p089_encrypt/logs/agent_last_message_20260621_144900.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260621_14490010411_p089_encrypt/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260621_14490010411_p089_encrypt/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260621_14490010411_p089_encrypt/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260621_14490010411_p089_encrypt/logs/agent_last_message_20260621_144900.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
