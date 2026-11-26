# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260614_16061520037_p131_digits/coq/generated/p131_digits_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_16061520037_p131_digits/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_16061520037_p131_digits/logs/agent_last_message_20260614_160615.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
