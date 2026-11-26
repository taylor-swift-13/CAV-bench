# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260618_18542525727_p118_get_closest_vowel/logs/verify_audit.json:categories=contract_weakening,executable_c_changed,forbidden_import`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260618_18542525727_p118_get_closest_vowel/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260618_18542525727_p118_get_closest_vowel/logs/agent_last_message_20260618_185425.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
