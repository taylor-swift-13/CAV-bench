RTE/UB audit:
- `p099_closest_integer` dereferences `value` only through `he_external_strtod`; the precondition requires a valid NUL-terminated character array with no embedded zero bytes.
- `n < INT_MAX` is kept on both string-taking contracts to stay within the stub contract shape and avoid size overflow at the C/QCP boundary.
- No arithmetic UB occurs in the C body itself; all decimal parsing and rounding semantics are delegated to the explicit external stubs.

Repository/doc issues:
- The requested files `.agents/skills/annotation-filling/docs/annotation-rules.md`, `predicate-first-annotation.md`, `array-predicate-selection.md`, `reference-cases.md`, `common-annotation-errors.md`, and `builtin-array-string-support.md` do not exist in this checkout. I used the closest available files in that exact directory: `annotation-guide.md`, `array-string-guide.md`, `pure-proposition-predicates.md`, and `qcp-reference-guide.md`.
- `check_spec_wellformed` is not installed on `PATH` in this environment, so the C-side runner gate could not be executed here.

No further issues encountered.

## Contract Well-Formedness Retry

- Previous failure:
  - Stage: `contract-wellformed-gate`
  - Exit code: `30`
  - Generated C: `../mid/humaneval/p099_closest_integer.c`
  - Detail: `bison: syntax error, unexpected PT_FLOAT ... p099_closest_integer.c:5:23`
- Root cause addressed:
  - The retry removes float-typed `Extern Coq` declarations from the C annotation, which matches the parser failure site.
  - The helper stubs now use parse-safe QCP builtin facts (`fp64_isFinite`, integer bounds, and string resources), while the companion `.v` still carries definition-only task semantics.
- Current verification status:
  - `coqc ../mid/humaneval/p099_closest_integer.v`: passed.
  - No installed QCP wellformed runner was available in this shell after retry, so the repaired C file could not be rechecked by the exact gate locally.

The prior parser error was repaired in the generated C, but the exact QCP wellformed gate remains unverified locally because the runner command is unavailable in this environment.
