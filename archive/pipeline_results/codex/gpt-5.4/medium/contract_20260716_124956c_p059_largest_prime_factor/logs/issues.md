RTE/UB audit:
- Required `1 < n` so `%` and `/` only use positive divisors and the algorithm stays in its intended domain.
- Required `n <= 2147302921` so every evaluation of `i * i` in the `for` guard stays within signed 32-bit `int`. This bound is `46339^2`; after the loop increment, the next guard can evaluate at most `i = 46340`, and `46340^2` still fits in `int`.

Gate notes:
- The user-requested QCP doc paths under `.agents/skills/annotation-filling/docs/` did not exist in this repo. I used the closest existing docs in that same directory instead: `annotation-guide.md`, `pure-proposition-predicates.md`, `array-string-guide.md`, `qcp-reference-guide.md`, plus the listed `spec-quality-checklist.md`.
- `check_spec_wellformed` was not available on `PATH`, so that gate could not be run directly.
- `coqc ../mid/humaneval/p059_largest_prime_factor.v` passed.
