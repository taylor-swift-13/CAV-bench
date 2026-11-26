# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260619_1851307440_p146_specialFilter/logs/agent_stderr_20260619_185130.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260619_1851307440_p146_specialFilter/logs/verify_audit.json:categories=contract_weakening,forbidden_import`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260619_1851307440_p146_specialFilter/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260619_1851307440_p146_specialFilter/logs/agent_last_message_20260619_185130.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
