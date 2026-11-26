# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `75`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260613_0113242790_p011_string_xor/logs/agent_stderr_20260613_011324.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260613_0113242790_p011_string_xor/coq/generated/p011_string_xor_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260613_0113242790_p011_string_xor/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_0113242790_p011_string_xor/logs/agent_last_message_20260613_011324.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
