# Issues

- 2026-07-19: Initial symexec failed in `signed_digit_score` due to missing loop annotations. Added loop invariants for the digit loops and the array copy/sort loops.
- 2026-07-19: Repeated symexec failures moved from local alias lookup on `data`/`score` to the struct pointer alias `out` in the first copy loop.
- 2026-07-19: Simplified the implementation by splitting the combined copy/score loop into separate copy and score loops, but symexec still fails at the first copy loop with:
  - `cannot find the program variable out(442) in assertion`
  - current location: `verify_20260720_02551426531_p145_order_by_points.c:163:8`
- 2026-07-19: Current blocker is annotation shape around the first loop’s `out->data[i] = nums[i];` read/write; the engine still does not accept the `out` alias in the loop assertion.

Final Result: Incomplete

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_02551426531_p145_order_by_points/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_02551426531_p145_order_by_points/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_02551426531_p145_order_by_points/logs/agent_last_message_20260720_025514.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
