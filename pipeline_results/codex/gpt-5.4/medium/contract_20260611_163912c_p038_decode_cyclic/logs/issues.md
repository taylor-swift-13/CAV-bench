RTE/UB audit:

- Added `0 <= n && n + 1 < INT_MAX` so the `strlen` result can be passed to `malloc_char_array(n + 1)` without signed overflow and while satisfying the stub bound.
- Preserved the input-string side condition `(forall k, 0 <= k < n => Znth(k, l, 0) != 0)` required by the official workflow for `CharArray::full(..., app(l, cons(0, nil)))`.
- Added the same no-zero fact for the existential output list so the returned buffer is specified as a valid NUL-terminated string payload, not only as raw bytes.
- No semantic rewrite was made to the C implementation; only function contracts and a definition-only companion Coq relation were introduced.

Gate status:

- `coqc` passed for `../mid/humaneval/p038_decode_cyclic.v` when run with the repository `_CoqProject` loadpath.
- `check_spec_wellformed` could not be run from the current environment: `type -a check_spec_wellformed check-spec-wellformed qcp` returned no executable entry.
