# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260618_18434713714_p114_minSubArraySum/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260618_18434713714_p114_minSubArraySum/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260618_18434713714_p114_minSubArraySum/logs/agent_last_message_20260618_184347.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
