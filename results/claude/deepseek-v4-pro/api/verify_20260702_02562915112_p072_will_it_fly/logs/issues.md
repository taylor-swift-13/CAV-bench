# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_02562915112_p072_will_it_fly/logs/agent_stderr_20260702_025629.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_02562915112_p072_will_it_fly/logs/verify_audit.json:categories=forbidden_import,manual_axiom,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_02562915112_p072_will_it_fly/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_02562915112_p072_will_it_fly/logs/agent_last_message_20260702_025629.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
