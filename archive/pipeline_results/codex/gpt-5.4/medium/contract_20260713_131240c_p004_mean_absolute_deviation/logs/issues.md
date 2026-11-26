RTE/UB audit:
- `numbers != 0` is required before any `numbers[i]` read.
- `0 < numbers_size` is required to avoid division by zero.
- The implementation was kept semantically aligned with the task by replacing `fabsf(numbers[i] - avg)` with an equivalent branch on `diff`, so no standard-library header is needed during QCP parsing.

Requested QCP docs:
- The required `.agents/skills/annotation-checking/docs/spec-quality-checklist.md` path is absent in this checkout.
- The required `.agents/skills/annotation-filling/docs/{annotation-rules,predicate-first-annotation,array-predicate-selection,reference-cases,common-annotation-errors,builtin-array-string-support}.md` paths are absent in this checkout.

Gate failures addressed in retry 4:
- Removed unsupported `#include <...>` directives that previously caused the bison error `unexpected PT_LESS, expecting PT_STRINGLIT`.
- Removed the float postcondition `0 <= __return`, which triggered `Cannot unify types Z and fp32`.
- Confirmed that `linux-binary/symexec` is present locally and accepts the file through parsing/type-checking when invoked as:
  `linux-binary/symexec -s 0 --input-file=../mid/humaneval/p004_mean_absolute_deviation.c --goal-file=<tmp> --proof-auto-file=<tmp> --proof-manual-file=<tmp>`

Current blocker:
- Local symexec now reaches the first memory read in `numbers[i]` and fails with:
  `Cannot derive the precondition of Memory Read.`
- The visible allowed example roots expose `IntArray`, `UIntArray`, `LongArray`, `CharArray`, and pointer-array predicates/strategies, but no float-array predicate or strategy.
- Without a visible float-memory model, this checkout does not support a QCP contract that both:
  1. states the mathematical effect over the input float sequence, and
  2. supplies the readable spatial resource needed for symbolic execution of `float* numbers`.

Result:
- `../mid/humaneval/p004_mean_absolute_deviation.c` is now syntax-clean with only function-level `Require`/`Ensure` and no verify-stage annotations.
- The contract still cannot complete symbolic execution in this checkout because float-array support is missing.

Final Result: Fail
