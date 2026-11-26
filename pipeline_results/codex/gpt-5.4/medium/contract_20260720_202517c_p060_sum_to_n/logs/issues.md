RTE/UB audit:
- Added `0 <= n && n <= 46340` so the intermediate signed `int` multiplication `n * (n + 1)` cannot overflow before division.

QCP doc path note:
- The requested files under `.agents/skills/annotation-filling/docs/` named `annotation-rules.md`, `predicate-first-annotation.md`, `array-predicate-selection.md`, `reference-cases.md`, `common-annotation-errors.md`, and `builtin-array-string-support.md` do not exist in this checkout.
- Used the available closest docs in that same directory instead: `annotation-guide.md`, `pure-proposition-predicates.md`, and `array-string-guide.md`.

Gate note:
- `check_spec_wellformed` is not available on `PATH` in this environment, so that required contract gate could not be run here.
- Fallback syntax check passed: `cc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p060_sum_to_n.c`.
