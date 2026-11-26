# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260612_23432515640_p006_parse_nested_parens/logs/agent_stderr_20260612_234325.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260612_23432515640_p006_parse_nested_parens/coq/generated/p006_parse_nested_parens_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260612_23432515640_p006_parse_nested_parens/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260612_23432515640_p006_parse_nested_parens/logs/agent_last_message_20260612_234325.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
