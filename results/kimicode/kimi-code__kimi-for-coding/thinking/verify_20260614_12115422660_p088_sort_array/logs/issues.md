# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260614_12115422660_p088_sort_array/logs/agent_stderr_20260614_121154.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260614_12115422660_p088_sort_array/coq/generated/p088_sort_array_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_12115422660_p088_sort_array/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_12115422660_p088_sort_array/logs/agent_last_message_20260614_121154.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
