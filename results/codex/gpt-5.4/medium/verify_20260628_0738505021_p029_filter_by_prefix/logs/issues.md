## Current Blocking Issue

- Phase: annotation / symexec
- File: `QCP_examples/CAV/verify_20260628_0738505021_p029_filter_by_prefix/verify_20260628_0738505021_p029_filter_by_prefix.c`
- Blocking point: loop body before `strncmp(cur, prefix, plen)`, then the added `which implies` block at the same site.

## Symptoms

- Initial symexec failure: could not derive `strncmp` precondition from the row extracted out of `CharPtrArray2::full`.
- After adding row-splitting assertions and a `which implies` / `Given` bridge, symexec got past the raw call-precondition shape but now fails on the bridge itself.
- Current concrete error:
  - `Finish Printing Partial Solve Which Implies Error`
  - line around the `which implies` block before `strncmp`
  - residual spatial goal is the output buffer frame:
    - `PtrArray.seg(data, 0, Zlength(output_rows), output_ptrs)`
    - `PtrArray.undef_seg(data, Zlength(output_rows), Zlength(rows))`

## What Was Tried

- Added a loop invariant carrying:
  - stable inputs
  - `plen == string_length(prefix_l)`
  - output buffer ownership via `PtrArray::seg` / `PtrArray::undef_seg`
  - logical progress via `filter_prefix_state_29`
- Split `CharPtrArray2::full` at index `i` into:
  - `CharPtrArray2::missing_i(...)`
  - current pointer cell
  - current row string resource
- Exposed current row facts:
  - `Znth(i, rows, nil) == c_string(row_payload_z_29(...))`
  - `valid_string(row_payload_z_29(...))`
  - length bound
- Tried both:
  - direct call-precondition derivation from `Assert`
  - `which implies` + `Given` + `where`
- Removed duplicate `out->data == data` pure field facts that were causing `dup_data_at_error`.

## Current Diagnosis

- No contract/program semantic mismatch has been identified.
- The remaining blocker is a symexec framing issue: the `which implies` bridge can expose the string-call precondition, but QCP still fails to carry the `PtrArray.seg` / `PtrArray.undef_seg` frame through that bridge in the required shape.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_0738505021_p029_filter_by_prefix/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_0738505021_p029_filter_by_prefix/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260628_0738505021_p029_filter_by_prefix/logs/agent_last_message_20260628_073850.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
