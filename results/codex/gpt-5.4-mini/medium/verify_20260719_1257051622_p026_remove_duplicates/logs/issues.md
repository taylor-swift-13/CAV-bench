# Issues

- Symexec initially failed on `contains` because the loop had no invariant at all.
- Added loop invariants for `contains`, the first duplicate-tracking loop, and the second duplicate-tracking loop.
- Repeated symexec failures moved from parser issues (`[]`/helper declarations) to resource-bridge failures around the `out` struct pointer and its `data` field.
- Current blocking failure: `cannot find the program variable out(402) in assertion` at `verify_20260719_1257051622_p026_remove_duplicates.c:127:4` during the first duplicate-tracking loop.
- Most recent attempts used `has_permission(&out)`, `data_at(&(out -> data), data)`, and a split pure/spatial invariant, but QCP still fails to keep `out` alive across the loop boundary.
- No contract-program mismatch has been confirmed. This is an annotation/symexec bridge issue, not a semantic contradiction in the contract.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_1257051622_p026_remove_duplicates/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_1257051622_p026_remove_duplicates/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_1257051622_p026_remove_duplicates/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_1257051622_p026_remove_duplicates/logs/agent_last_message_20260719_125705.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
