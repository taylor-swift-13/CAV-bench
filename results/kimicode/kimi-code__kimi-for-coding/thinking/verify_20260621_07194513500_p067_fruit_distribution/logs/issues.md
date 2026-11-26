# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260621_07194513500_p067_fruit_distribution/logs/agent_stderr_20260621_071945.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260621_07194513500_p067_fruit_distribution/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260621_07194513500_p067_fruit_distribution/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260621_07194513500_p067_fruit_distribution/logs/agent_last_message_20260621_071945.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
