RTE/UB audit:

- Required `0 <= n && n < INT_MAX - 1` so `n + 1` is a valid positive length for `malloc_char_array` and loop/index writes to `out[i]` and `out[n]` stay in bounds.
- Required every input byte to satisfy `97 <= Znth(k, l, 0) <= 122`; this rules out signed-char surprises and keeps `(s[i] + 21 - 97) % 26 + 97` within `97..122`, so the assignment back to `char` is safe.
- `strlen` stub keeps the standard no-zero interior side condition required for C strings.

Gate results:

- `gcc -fsyntax-only -Wno-builtin-declaration-mismatch -I../mid/humaneval ../mid/humaneval/p050_decode_shift.c`: passed.
- `check_spec_wellformed`: could not run because `check_spec_wellformed` is not available in the current shell environment (`command -v` and `type` both failed).

No other issues encountered.
