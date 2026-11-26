# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260724_21204720147_p095_check_dict_case/logs/agent_stderr_20260724_212048.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260724_21204720147_p095_check_dict_case/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260724_21204720147_p095_check_dict_case/logs/verify_audit.json:categories=proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260724_21204720147_p095_check_dict_case/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260724_21204720147_p095_check_dict_case/logs/agent_last_message_20260724_212048.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
