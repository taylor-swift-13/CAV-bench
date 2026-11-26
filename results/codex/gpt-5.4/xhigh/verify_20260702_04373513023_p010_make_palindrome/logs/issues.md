# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260702_04373513023_p010_make_palindrome/deps/p010_make_palindrome.v differs from /home/yangfp/CAV/C/CAV-bench/input/humaneval/p010_make_palindrome.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_04373513023_p010_make_palindrome/logs/agent_last_message_20260702_043736.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_04373513023_p010_make_palindrome/logs/agent_stderr_20260702_043736.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`
