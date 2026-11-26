## Issues

- Case: `verify_20260615_1358557229_p145_order_by_points`
- Current phase: annotation / symexec bring-up
- Status: blocked on first copy loop in `p145_order_by_points`

### Symexec failures observed

- Initial failure:
  - `Lack of assertions in some paths for the loop!`
  - Location: `verify_20260615_1358557229_p145_order_by_points.c:84`
  - Fixed by adding loop invariants for the arithmetic loops in `signed_digit_score`.
- Subsequent failures moved to `p145_order_by_points`:
  - `cannot find the program variable out` at several attempts around the first loop and first-loop pre-assert.
  - `cannot find the program variable data` / `Cannot derive the precondition of Memory Read` at the first copy loop, location `verify_20260615_1358557229_p145_order_by_points.c:187-190`.

### What was tried

- Added loop invariants for:
  - `signed_digit_score` first `while (t >= 10)`
  - `signed_digit_score` second `while (p * 10 <= t)`
  - `signed_digit_score` third `while (t > 0)`
  - first copy loop in `p145_order_by_points`
  - outer and inner bubble-sort loops in `p145_order_by_points`
- Tried multiple frame styles for the first copy loop:
  - `data_at` / `store` on `out->data` and `out->size`
  - `store` / `has_permission` on local pointers `out`, `data`, `score`
  - pure bridges using `@pre`
  - moving `out` field resources to a pre-loop assertion
  - switching `IntArray::seg` / `undef_seg` bases between `data@pre` and `data`

### Current best diagnosis

- The remaining blocker is not the arithmetic loops.
- The copy loop likely needs a different frame shape for the local pointer / array resources around `data` and `score`.
- The current invariant still fails before the first copy loop can prove the memory read precondition for `nums[i]`.

### Suggested next move

- Rework the first copy loop to a smaller, array-copy-only invariant modeled after `array_auto.c` / `array_cases.c`.
- Keep `out` / struct-field resources outside the first loop if possible, then reintroduce them only after the copy phase.
- Re-run symexec from the current annotation scratch after simplifying that first loop frame.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260615_1358557229_p145_order_by_points/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_1358557229_p145_order_by_points/logs/agent_last_message_20260615_135855.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
