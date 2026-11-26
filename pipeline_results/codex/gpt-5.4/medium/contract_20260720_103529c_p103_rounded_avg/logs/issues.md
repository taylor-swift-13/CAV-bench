RTE/UB audit:
- Restricted the function contract to the stated problem domain `1 <= n`, `1 <= m`, and `n + m <= INT_MAX` so the implementation avoids signed overflow in `n + m`, keeps `(n + m) / 2` positive, and makes both allocation sizes (`3` and `digits + 1`) valid.
- The returned character sequence is specified with `CharArray::full(..., app(out, cons(0, nil)))` plus a no-interior-zero condition, so the result is a valid NUL-terminated nonempty string on every allowed input.

Gate status:
- `coqc ../mid/humaneval/p103_rounded_avg.v` passed.
- `check_spec_wellformed` could not be run in this environment because no such executable was available on `PATH`.
