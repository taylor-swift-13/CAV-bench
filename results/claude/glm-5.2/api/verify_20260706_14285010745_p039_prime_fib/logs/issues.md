# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_14285010745_p039_prime_fib/logs/agent_stderr_20260706_142851.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_14285010745_p039_prime_fib/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_14285010745_p039_prime_fib/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_14285010745_p039_prime_fib/logs/agent_last_message_20260706_142851.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
