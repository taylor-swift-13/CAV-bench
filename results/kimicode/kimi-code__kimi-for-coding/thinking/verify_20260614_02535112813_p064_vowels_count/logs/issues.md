# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260614_02535112813_p064_vowels_count/logs/agent_stderr_20260614_025351.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `generated_helper_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260614_02535112813_p064_vowels_count/coq/generated/test_entail1_debug.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_02535112813_p064_vowels_count/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_02535112813_p064_vowels_count/logs/agent_last_message_20260614_025351.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
