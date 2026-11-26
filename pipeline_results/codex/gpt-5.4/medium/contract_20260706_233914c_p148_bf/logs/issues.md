RTE/UB audit:
- `planet1` and `planet2` are required to satisfy `store_string`, `valid_string`, and `string_length(...) < INT_MAX`, which covers valid pointers, terminating NUL, and `strcmp` safety.
- All loop bounds are fixed within `[0, 8]`; `pos1`, `pos2`, `m`, and `out.size` stay in small signed-int ranges, so there is no signed overflow risk in the raw implementation.
- The second loop writes at most 6 entries into `out_buf[8]`, so the output buffer write is in bounds.

Verification-friendly rewrite notes:
- The frontend does not support function-local `static` storage, so the two static arrays from the raw reference implementation were lifted to file scope without changing the algorithm or the returned values.
- The contract models the returned slice contents via `CharPtrArray2::full(..., rows)` and a definition-backed companion `p148_bf.v`.

Gate notes:
- `coqc` succeeds for `../mid/humaneval/p148_bf.v` when run with the repository `_CoqProject` logical-path mappings.
- An exact `check_spec_wellformed` executable was not available on `PATH` in this environment.
- `linux-binary/symexec` accepts the new headers/spec syntax and reaches symbolic execution; it then stops at the function body with `Cannot derive the precondition of Memory Read` on the global planet table, which is expected to require later verify-phase resources/annotations rather than a contract-syntax fix.
