# Issues

RTE/UB audit:
- Required `store_string(str, l)` so `str` denotes a valid NUL-terminated readable buffer.
- Required `Zlength(l) == n`, `0 <= n`, and `n < INT_MAX` so the returned `int` length and loop counter stay within signed `int` range.
- Required the explicit no-zero property on `l` for all indices `0 <= k < n`, matching the contract-stage string rule and ruling out an earlier internal NUL before the terminator.

No issues encountered.
