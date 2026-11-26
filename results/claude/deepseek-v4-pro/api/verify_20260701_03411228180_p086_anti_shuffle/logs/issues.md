# Issues Report - p086_anti_shuffle

## Status: contract_program_mismatch_blocker

## Summary
The current program `p086_anti_shuffle` cannot be verified by QCP's symbolic executor due to fundamental limitations in handling function calls inside loops when the array content specifications involve opaque Coq functions (`anti_out_prefix`, `anti_cur_prefix`).

## Root Cause Analysis

### 1. Opaque Functions in Array Content
The invariant uses `anti_out_prefix(i, l)` and `anti_cur_prefix(i, l)` as array contents in `CharArray::full` predicates. These are defined in an external Coq file (`p086_anti_shuffle.v`) and are opaque to the symexec. The symexec cannot reduce `anti_out_prefix(0, l)` to `[]`, causing the initial invariant check to fail.

### 2. Function Call Variable Consumption
QCP consumes caller variables when they are passed as function parameters. After `copy_char_array(out, old_out_len, cur, old_cur_len, cap)`, the variables `old_out_len`, `old_cur_len`, and `cap` are consumed. The resource expressions in the function's postcondition reference these consumed variables, making subsequent array operations fail.

### 3. CharArray Strategy Limitations
The CharArray strategy does not support overwriting array elements with different values (only reading and extending). The program's pattern of `cur_len = 0` followed by `cur[0] = new_char` attempts to overwrite, which the strategy cannot handle.

## Attempted Fixes
- **exists form invariant**: Separates opaque functions into pure facts inside `exists`, allowing the invariant check to pass. However, the existential variables prevent the symexec from executing array writes inside the loop body.
- **Concrete outside constraints**: Adding `out_len <= i + 1 && cur_len <= i + 1` outside the `exists` helps the invariant check at `i=0` but doesn't resolve the function call consumption issue.
- **Pre-computed sum variable**: Computing `sum = old_out_len + old_cur_len` before the function call avoids referencing consumed variables, but the resource expression from the function still references consumed variables.
- **Reorder operations**: Moving the array write before `free_char_array` avoids one consumption issue but the `copy_char_array` consumption remains.
- **Removing assertions**: The `undef_full` to `full + undef_seg` conversion requires entailment witnesses that cannot be automatically generated for opaque content.

## Recommended Action
This case should return to Contract/user decision. Options:
1. Redesign the specification to use simpler, reducible content predicates
2. Restructure the program to avoid function calls inside the loop (inline operations)
3. Implement custom CharArray strategy rules for the needed operations
4. Use a different verification tool or approach

## Test Evidence
- Simple non-space loop pattern works: `cur[cur_len] = s[i]; cur_len++` with `nil` content
- `exists` form invariant passes the loop entry check but fails at first write
- `sort_char_array` causes segfault when used with complex content
- `copy_char_array` consumes caller variables, breaking subsequent operations
