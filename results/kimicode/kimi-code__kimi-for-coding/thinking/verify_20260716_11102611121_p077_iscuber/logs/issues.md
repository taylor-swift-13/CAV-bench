# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260716_11102611121_p077_iscuber/deps/p077_iscuber.v differs from /home/yangfp/CAV/2.0.4/CAV-bench/input/humaneval/p077_iscuber.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260716_11102611121_p077_iscuber/logs/agent_last_message_20260716_111026.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260716_11102611121_p077_iscuber/logs/agent_stderr_20260716_111026.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260716_11102611121_p077_iscuber/logs/leakage_audit.json:categories=ground_truth_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260716_11102611121_p077_iscuber/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260716_11102611121_p077_iscuber/logs/agent_last_message_20260716_111026.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
