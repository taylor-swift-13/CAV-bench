# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260622_04512231655_p118_get_closest_vowel/deps/p118_get_closest_vowel.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p118_get_closest_vowel.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260622_04512231655_p118_get_closest_vowel/logs/agent_last_message_20260622_045122.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260622_04512231655_p118_get_closest_vowel/logs/agent_stderr_20260622_045122.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260622_04512231655_p118_get_closest_vowel/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260622_04512231655_p118_get_closest_vowel/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260622_04512231655_p118_get_closest_vowel/logs/agent_last_message_20260622_045122.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
