RTE/UB audit:
- Required `n < INT_MAX - 1` so `n + 1` is safe for `malloc_char_array(n + 1)` and for the terminating write `out[n] = 0`.
- Required each input byte to satisfy `0 < Znth(k, l, 0) < 128` so `str[i]` is a non-NUL ASCII byte and the case-flip arithmetic stays within a portable `char` range.
- `check_spec_wellformed` is not available on the current PATH, so the official spec gate could not be executed in this environment.
