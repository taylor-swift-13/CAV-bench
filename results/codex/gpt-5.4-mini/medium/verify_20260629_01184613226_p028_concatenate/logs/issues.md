## Issues

### 2026-06-29

- Symexec failed repeatedly while proving the `concatenate` case.
- First failure: `strlen(cur)` in the first loop could not derive its precondition until the annotation exposed the current row pointer and string payload facts.
- Current blocker: `memcpy(out + k, cur, len)` still fails its precondition at `verify_20260629_01184613226_p028_concatenate.c:172`.
- Relevant current annotation sites:
  - `verify_20260629_01184613226_p028_concatenate.c:124-172`
  - `verify_20260629_01184613226_p028_concatenate.c:149-172`
- The second loop now exposes:
  - `store_string(cur, row_payload_z_28(...))`
  - `total_prefix_state_28(rows, strings_size, total)`
  - `copy_prefix_state_28(rows, i, k, concat_prefix_payload_28(rows, i))`
  - `CharArray::undef_full(out + k, len)`
  - `CharArray::full(cur, len + 1, c_string(row_payload_z_28(...)))`
  - `all_ascii(row_payload_z_28(...))`
  - `Zlength(row_payload_z_28(...)) == len`
- Even with those facts, QCP still reports `Cannot derive the precondition of function memcpy for spec (null)`.
- Generated target files exist but are zero-byte placeholders:
  - `p028_concatenate_goal.v`
  - `p028_concatenate_proof_auto.v`
  - `p028_concatenate_proof_manual.v`
  - `p028_concatenate_goal_check.v`
- No Coq compile sequence was run to completion because the symexec stage did not generate usable content.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_01184613226_p028_concatenate/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_01184613226_p028_concatenate/logs/agent_last_message_20260629_011846.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
