# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_04205631612_p036_fizz_buzz/logs/agent_stderr_20260804_042056.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_04205631612_p036_fizz_buzz/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_04205631612_p036_fizz_buzz/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_04205631612_p036_fizz_buzz/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_04205631612_p036_fizz_buzz/logs/agent_last_message_20260804_042056.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
