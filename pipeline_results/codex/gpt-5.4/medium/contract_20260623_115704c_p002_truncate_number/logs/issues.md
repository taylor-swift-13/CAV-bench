RTE/UB audit:
- The function keeps the contract-stage body `number - (float)((int)number)`.
- The precondition is now definition-only in `../mid/humaneval/p002_truncate_number.v` as `truncate_number_pre`.
- `truncate_number_pre` accepts only nonnegative finite inputs whose truncation-to-int result is strictly below `INT_MAX`.
- This excludes negative inputs, negative zero, NaN, infinities, and float-to-int cast overflow, so the body has no cast UB on the admitted domain.
- On that domain, C truncation toward zero equals `floorf`, so the body remains equivalent to the original problem semantics.

Retry fix for the `Z`/`fp32` wellformed failure:
- Attempts 1 and 2 failed because the C annotation used direct float comparisons and equalities, which forced QCP to unify integer logic with `fp32`.
- The C contract now uses imported external predicates only:
  - `truncate_number_pre(number)`
  - `truncate_number_spec(number, __return)`
- The mathematical effect moved to the companion definition-only file `../mid/humaneval/p002_truncate_number.v`, so the mid C file contains no verify-stage `Inv`/`Assert`/`which implies` annotations.

Gate results:
- `gcc -std=c11 -fsyntax-only ../mid/humaneval/p002_truncate_number.c`: passed.
- `coqc ../mid/humaneval/p002_truncate_number.v`: passed.
- Official QCP `check_spec_wellformed`: not runnable in this environment because no runner entrypoint is exposed via `PATH`.

Status:
- This retry specifically replaces the ill-formed direct-float annotation with a definition-only companion model intended to avoid the previous `Cannot unify types Z and fp32` failure.
