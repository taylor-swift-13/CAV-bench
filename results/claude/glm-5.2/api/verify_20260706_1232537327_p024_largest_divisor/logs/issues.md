# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260706_1232537327_p024_largest_divisor/deps/p024_largest_divisor.v differs from /home/yangfp/CAV/DLC/CAV-bench/input/humaneval/p024_largest_divisor.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_1232537327_p024_largest_divisor/logs/agent_last_message_20260706_123253.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_1232537327_p024_largest_divisor/logs/agent_stderr_20260706_123253.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`
