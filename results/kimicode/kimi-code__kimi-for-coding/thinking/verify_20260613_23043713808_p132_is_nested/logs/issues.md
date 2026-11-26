# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260613_23043713808_p132_is_nested/deps/p132_is_nested.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p132_is_nested.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_23043713808_p132_is_nested/logs/agent_last_message_20260613_230437.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260613_23043713808_p132_is_nested/logs/agent_stderr_20260613_230437.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `generated_helper_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260613_23043713808_p132_is_nested/coq/generated/debug_interactive.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260613_23043713808_p132_is_nested/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_23043713808_p132_is_nested/logs/agent_last_message_20260613_230437.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
