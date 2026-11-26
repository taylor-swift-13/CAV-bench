# Contract Issues

## Missing QCP Docs In Checkout

- Required paths under `.agents/skills/...` were requested by workflow, but `.agents` is empty in this checkout.
- Proceeded with the repo-level contract skill and targeted QCP example files that are present.

## Attempt 4 Contract Repair

- Rewrote the postcondition in `../mid/humaneval/p003_below_zero.c` to a two-branch disjunction matching QCP example style for boolean-like returns.
- The regenerated mid C still uses only function-level `Require` and `Ensure` annotations and keeps the required bare verification includes.

## RTE And UB Audit

- `operations_size` is required to satisfy `0 <= operations_size && operations_size < INT_MAX`.
- `IntArray::full(operations, operations_size, l)` supplies the readable array footprint for all indexed accesses.
- Signed-overflow risk in `num += operations[i]` is excluded by requiring every prefix sum `sum(sublist(0, i, l))` to stay within `INT_MIN..INT_MAX`.

## Current Status

- Mid C regenerated and patched.
- No `.v` file was needed because the contract uses shared list/array functions already exposed by the common verification headers.
- `check_spec_wellformed` could not be run in this environment because the command was not found in `PATH`.

No other issues encountered in this retry.
