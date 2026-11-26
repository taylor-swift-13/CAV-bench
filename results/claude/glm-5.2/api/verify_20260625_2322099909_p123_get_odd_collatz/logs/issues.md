# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `missing staged bare spec dep: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260625_2322099909_p123_get_odd_collatz/deps/p123_get_odd_collatz.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260625_2322099909_p123_get_odd_collatz/logs/agent_last_message_20260625_232209.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260625_2322099909_p123_get_odd_collatz/logs/agent_stderr_20260625_232209.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260625_2322099909_p123_get_odd_collatz/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260625_2322099909_p123_get_odd_collatz/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260625_2322099909_p123_get_odd_collatz/logs/agent_last_message_20260625_232209.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
