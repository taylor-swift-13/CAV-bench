# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260613_18062114356_p046_fib4/deps/p046_fib4.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p046_fib4.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_18062114356_p046_fib4/logs/agent_last_message_20260613_180621.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260613_18062114356_p046_fib4/logs/agent_stderr_20260613_180621.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`
