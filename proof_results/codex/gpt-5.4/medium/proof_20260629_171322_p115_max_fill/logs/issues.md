# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/DLC/CAV/proof_results/codex/gpt-5.4/medium/proof_20260629_171322_p115_max_fill/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/proof_results/codex/gpt-5.4/medium/proof_20260629_171322_p115_max_fill/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/proof_results/codex/gpt-5.4/medium/proof_20260629_171322_p115_max_fill/logs/agent_last_message_20260629_171322.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
