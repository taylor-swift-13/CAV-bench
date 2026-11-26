# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260627_2119115577_p155_even_odd_count/logs/agent_stderr_20260627_211912.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260627_2119115577_p155_even_odd_count/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260627_2119115577_p155_even_odd_count/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260627_2119115577_p155_even_odd_count/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260627_2119115577_p155_even_odd_count/logs/agent_last_message_20260627_211912.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
