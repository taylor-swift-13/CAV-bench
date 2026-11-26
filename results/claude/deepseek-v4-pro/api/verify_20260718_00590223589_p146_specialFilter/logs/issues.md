# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260718_00590223589_p146_specialFilter/logs/agent_stderr_20260718_005902.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260718_00590223589_p146_specialFilter/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260718_00590223589_p146_specialFilter/logs/verify_audit.json:categories=executable_c_changed,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260718_00590223589_p146_specialFilter/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260718_00590223589_p146_specialFilter/logs/agent_last_message_20260718_005902.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
