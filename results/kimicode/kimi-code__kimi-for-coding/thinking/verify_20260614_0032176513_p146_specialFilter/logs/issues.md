# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `75`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260614_0032176513_p146_specialFilter/logs/agent_stderr_20260614_003217.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260614_0032176513_p146_specialFilter/coq/generated/p146_specialFilter_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_0032176513_p146_specialFilter/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_0032176513_p146_specialFilter/logs/agent_last_message_20260614_003217.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
