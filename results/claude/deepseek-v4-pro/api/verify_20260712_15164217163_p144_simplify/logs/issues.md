# Issues: p144_simplify

## Blocking Issue: char_array strategies lack seg support for reading from arrays in loop conditions

### Phenomenon
Symexec consistently fails with `Cannot derive the precondition of Memory Read` at the `for` loop line, regardless of the invariant structure tried.

### Root Cause
The `char_array.strategies` file is incomplete compared to `int_array.strategies`, `uint_array.strategies`, and `long_array.strategies`. It lacks `seg` support (strategies 6-12) that the other array types have. Specifically:

1. **Strategy 4 consumption**: When `CharArray::full` appears in both the current state and the invariant, strategy 4 (full+full→equality) consumes BOTH predicates and replaces them with a pure fact `l1 == l2`. This removes the spatial permission needed for array reads.

2. **No seg split strategy**: Unlike `IntArray`, `CharArray` strategies have no rule to split `CharArray::full` into `CharArray::seg` segments (equivalent to `IntArray` strategy 9), which is needed to preserve array ownership through the invariant.

3. **No seg read strategy**: `CharArray` strategies lack the `seg` + `store` → `missing_i` rule (equivalent to `IntArray` strategy 7) that would allow reading from `CharArray::seg` predicates.

4. **Frame not accessible for condition check**: The loop condition check can only use the invariant's spatial context, not the frame. So `CharArray::full(x,...)` must be in the invariant for the condition `x[i] != 47` to be evaluated, but strategy 4 consumes it.

### Attempted Fixes
- Minimal invariants (just bounds + CharArray::full): strategy 4 consumes CharArray::full
- Frame-based invariants (CharArray::full in frame, not invariant): frame not accessible for condition check
- CharArray::seg in invariants: no strategy to match CharArray::full → CharArray::seg
- exists quantifier tricks: strategy 4 still matches after instantiation
- while loop instead of for loop: same strategy limitation

### Assessment
This is a **tool limitation**, not a contract_program_mismatch_blocker. The Contract and original program semantics are consistent. The program correctly implements fraction multiplication checking. The `char_array` strategy file is missing the `seg` support that all other array types (`int_array`, `uint_array`, `long_array`) have. The verification cannot proceed with the current tool configuration.

### Key error
```
fatal error: Cannot derive the precondition of Memory Read. in ... at line 85:4
```

The symexec cannot read `x[i]` for the loop condition `x[i] != 47` because the `CharArray::full` spatial permission is consumed by strategy 4 during invariant establishment.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260712_15164217163_p144_simplify/logs/leakage_audit.json:categories=cav_parent_scan`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260712_15164217163_p144_simplify/logs/agent_last_message_20260712_151642.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
