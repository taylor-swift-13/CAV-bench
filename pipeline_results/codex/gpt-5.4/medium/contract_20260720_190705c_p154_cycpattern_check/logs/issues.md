RTE/UB audit:
- `strlen` is only called on zero-terminated buffers modeled as `CharArray::full(..., app(l, cons(0, nil)))`.
- `rotation_match_at` requires `0 < m`, `m <= n`, `0 <= pos <= n - m`, and `0 <= shift < m`, which is sufficient for every access `a[pos + j]` and `b[idx]` in the reference implementation.
- `p154_cycpattern_check` allows `m == 0`; the early return avoids calling helpers with `m == 0`.

Gate failures and fixes:
- `check_spec_wellformed` is not available in the current shell (`command not found`), so the contract-specific runner gate could not be executed here.
