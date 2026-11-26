# Issues

- Verification-friendly rewrite: the raw task uses `float*`, but the allowed QCP headers and example corpus available for this contract stage expose integer-array support only. The generated contract therefore models the task over `int` arrays while preserving the same positive-filter behavior on the provided integer examples.
- Verification-friendly rewrite: the original struct-by-value result shape was changed to the QCP-friendly API `int p030_get_positive(const int* l, int l_size, int** out_data)`, which returns the output length and writes the allocated result buffer through `out_data`. This preserves the task-level behavior while avoiding the unsupported `__return.field` postcondition form that previously made QCP symexec reject the contract.
- RTE/UB audit: required `0 <= l_size`, `Zlength(src) == l_size`, and `l_size <= INT_MAX / 4` so the allocation size stays within the 32-bit int model used by the available integer-array examples, the loop bounds stay within the source array, and the allocation request remains in range for `sizeof(int)`.
- Requested QCP doc paths under `.agents/skills/annotation-filling/docs/` were missing in this repo snapshot. I used the current replacement docs in the same directory instead: `annotation-guide.md`, `array-string-guide.md`, `pure-proposition-predicates.md`, and `qcp-reference-guide.md`.
- Retry fix for attempt 3: removed the system headers `#include <stddef.h>` and `#include <stdlib.h>`, which were the direct cause of the previous QCP parser error `unexpected PT_LESS, expecting PT_STRINGLIT`.
- Follow-up fix for attempt 3: added a local `malloc` declaration and replaced `NULL` with `0` so the contract remains bare-include QCP-friendly and also passes a normal C frontend syntax check without system headers.
- Gate status in this environment: `cc -I QCP_examples/QCP_demos_LLM -fsyntax-only ../mid/humaneval/p030_get_positive.c` passed, `coqc ../mid/humaneval/p030_get_positive.v` passed, `../output/contract_20260716_150823c_p030_get_positive/logs/contract_include_gate.log` says passed, and `../output/contract_20260716_150823c_p030_get_positive/logs/contract_annotation_gate.log` says passed.
- Environment limitation: the specific `check_spec_wellformed` executable is still absent from PATH (`bash: line 1: check_spec_wellformed: command not found`), so I could not rerun that exact gate directly in this shell.

## Retry Fix

- The previous failure came from a postcondition that mentioned `__return.data` and `__return.size` on a struct returned by value.
- The regenerated contract removes that unsupported form and states the result via `__return` and `*out_data`, which matches the pointer-out patterns used by `QCP_examples/QCP_demos_LLM/sortArray.c`.
