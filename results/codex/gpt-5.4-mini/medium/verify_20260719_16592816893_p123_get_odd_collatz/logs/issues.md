# Issues

## Symexec annotation blocker

- Case: `verify_20260719_16592816893_p123_get_odd_collatz`
- Target: `p123_get_odd_collatz`
- Status: blocked on annotation / symexec shape

### What happened

- I added a loop invariant that tracks:
  - `problem_123_pre(n@pre)`
  - the current Collatz state via `collatz_list_to`
  - the odd-prefix state via `odd_collatz_prefix`
  - a writable `IntArray::seg` plus `IntArray::undef_seg`
- Symexec repeatedly failed on the mutable-array alias / loop-write boundary.

### Most recent failures

- `Assign Exec fail` at `verify_20260719_16592816893_p123_get_odd_collatz.c:95:4`
- Previous failures included:
  - `cannot find the program variable data ...` at the loop boundary
  - `cannot find the program variable out ...` / `res ...` when the loop invariant mentioned the struct pointer
  - parser failure on an inline lambda / implication syntax in the invariant

### Likely root cause

- The current annotation needs a more faithful QCP ownership shape for the allocated struct field and its array alias.
- The present loop invariant is not yet in the exact form that the executor expects for:
  - the first write `data[0] = 1`
  - the odd-branch append write `data[output_size] = n`
  - the final `sort_int_array(data, ...)` call

### Paths tried

- Direct `out->data` ownership in the loop invariant
- Local alias `data = out->data`
- `store(&(out -> data), ...)` / `data_at(...)` variants
- `With` binder for the hidden array pointer
- local `Assert` / `by local` bridge for the alias

### Next step

- Rework the annotation around the array allocation / aliasing contract, likely by reshaping the loop invariant and the pre-loop bridge so QCP can see the writable array state across the loop.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_16592816893_p123_get_odd_collatz/logs/leakage_audit.json:categories=cav_parent_scan`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_16592816893_p123_get_odd_collatz/logs/agent_last_message_20260719_165928.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
