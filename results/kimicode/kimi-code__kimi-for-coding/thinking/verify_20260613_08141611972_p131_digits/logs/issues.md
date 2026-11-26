# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260613_08141611972_p131_digits/logs/agent_stderr_20260613_081416.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `generated_helper_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260613_08141611972_p131_digits/coq/generated/debug2.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260613_08141611972_p131_digits/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_08141611972_p131_digits/logs/agent_last_message_20260613_081416.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
