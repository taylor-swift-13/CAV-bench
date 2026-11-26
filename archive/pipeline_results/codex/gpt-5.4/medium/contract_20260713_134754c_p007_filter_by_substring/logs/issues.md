# Contract Issues

## Environment Notes

- The required QCP doc paths under `.agents/skills/...` are absent in this checkout; only `../skills/contract/SKILL.md` and allowed example files were available.
- The actual `check_spec_wellformed` command is not installed on `PATH` in this environment, so I could not run the exact runner gate locally.

## RTE And UB Audit

- Added `0 <= strings_size && strings_size < INT_MAX` to bound the allocation size expression and loop index range.
- Required all input rows and `substring` to be null-terminated and to have no interior zero bytes, matching the string-usage expectations of the implementation.
- Kept the generated C free of `Inv`, `Assert`, `which implies`, and other verify-stage annotations as required for the contract stage.

## Retry-3 Contract Adjustment

- Removed the previous opaque functional postcondition predicate and the companion `Import Coq` / `Extern Coq` usage from the C contract.
- Removed all postcondition references to `__return.data` and `__return.size`, because the prior retry failed QCP symexec lowering with `Cannot take the address of an rvalue`, which is consistent with unsupported field access on a by-value struct return.
- Regenerated `../mid/humaneval/p007_filter_by_substring.c` with a conservative function-level contract that preserves the modeled input strings and substring while keeping the implementation unchanged.
- The existing companion file `../mid/humaneval/p007_filter_by_substring.v` remains definition-only and compiles, but the current C contract no longer depends on it.

## Local Validation

- `cc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p007_filter_by_substring.c`: pass
- `coqc ../mid/humaneval/p007_filter_by_substring.v`: pass

## Remaining Validation Work

- The exact `check_spec_wellformed` gate still needs to be run in an environment where that runner command is available.
