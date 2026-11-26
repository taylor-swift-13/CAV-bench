# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `75`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260613_13481915418_p055_fib/logs/agent_stderr_20260613_134819.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260613_13481915418_p055_fib/coq/generated/p055_fib_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260613_13481915418_p055_fib/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_13481915418_p055_fib/logs/agent_last_message_20260613_134819.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
