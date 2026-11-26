# Issues

- Requested QCP doc paths `.agents/skills/annotation-filling/docs/annotation-rules.md`, `predicate-first-annotation.md`, `array-predicate-selection.md`, `reference-cases.md`, `common-annotation-errors.md`, and `builtin-array-string-support.md` do not exist in this checkout. Used the current equivalents in the same exact doc directory: `annotation-guide.md`, `pure-proposition-predicates.md`, `array-string-guide.md`, and `qcp-reference-guide.md`.
- `check_spec_wellformed` was not found on `PATH`, so that runner gate could not be executed from this environment.
- No runtime-undefined-behavior issue remains under the chosen precondition `0 <= a && a < 100`. In particular, loop index and arithmetic stay in small signed-int range, division/modulo only occur with `i >= 2`, and no pointer or memory preconditions are needed.
