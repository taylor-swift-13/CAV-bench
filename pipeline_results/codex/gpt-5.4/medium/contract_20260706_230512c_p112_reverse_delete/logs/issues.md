Runner issue: `check_spec_wellformed` is not available in this environment (`command not found`), so the required spec wellformedness gate could not be executed here.

Host compiler note: `cc -fsyntax-only` passed, but emitted the expected built-in warning that our explicit `strlen` stub returns `int` instead of the host libc `size_t`.

Verification-friendly rewrites:
- Replaced the one-pass `malloc(n + 1)` construction of `filtered` with a two-pass count-then-fill version so the returned filtered string is allocated at its exact final length.
- Replaced `memcpy` of `"True"` / `"False"` with direct byte writes to avoid introducing an extra string-copy helper contract.

RTE/UB audit:
- Required both input strings to be NUL-terminated with no interior zero byte and lengths `< INT_MAX`.
- The counting, fill, and palindrome loops stay within bounds because `0 <= k <= n < INT_MAX`.
- `malloc_char_array` is only called with positive sizes `k + 1`, `5`, or `6`, all strictly below `INT_MAX`.
