# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_06415710745_p098_count_upper/logs/agent_stderr_20260804_064157.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_06415710745_p098_count_upper/logs/leakage_audit.json:categories=cav_parent_scan,ground_truth_access,other_cav_workspace_access,repo_annotated_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_06415710745_p098_count_upper/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_06415710745_p098_count_upper/logs/agent_last_message_20260804_064157.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
