# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260614_10044115179_p068_pluck/deps/p068_pluck.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p068_pluck.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_10044115179_p068_pluck/logs/agent_last_message_20260614_100441.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260614_10044115179_p068_pluck/logs/agent_stderr_20260614_100441.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260614_10044115179_p068_pluck/coq/generated/p068_pluck_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_10044115179_p068_pluck/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_10044115179_p068_pluck/logs/agent_last_message_20260614_100441.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
