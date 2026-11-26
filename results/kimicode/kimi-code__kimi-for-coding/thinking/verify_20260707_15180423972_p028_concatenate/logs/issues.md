# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260707_15180423972_p028_concatenate/deps/p028_concatenate.v differs from /home/yangfp/CAV/DLC/CAV-bench/input/humaneval/p028_concatenate.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260707_15180423972_p028_concatenate/logs/agent_last_message_20260707_151804.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260707_15180423972_p028_concatenate/logs/agent_stderr_20260707_151804.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260707_15180423972_p028_concatenate/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260707_15180423972_p028_concatenate/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260707_15180423972_p028_concatenate/logs/agent_last_message_20260707_151804.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
