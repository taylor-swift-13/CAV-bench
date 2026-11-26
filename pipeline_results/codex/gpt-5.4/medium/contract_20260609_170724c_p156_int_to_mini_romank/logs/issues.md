# Contract Issues

- RTE/UB audit: the precondition requires `1 <= number <= 1000`, which is enough to make all divisions and modulo operations well-defined and keep every intermediate integer (`number / 100`, `(number / 10) % 10`, `number % 10`, and the write index `k`) within `int` range. The function allocates `64` bytes, writes at most nine nonzero Roman characters plus the trailing zero, never dereferences a null pointer because `malloc_char_array` ensures `__return != 0`, and performs no shifts, signed-overflow-prone arithmetic, or out-of-bounds memory accesses.
- Gate issue encountered: the first `check_spec_wellformed` run timed out after 120 seconds when the target function used a fully inlined Roman-conversion body.
- Fix: refactored the `mid` C file to keep helper functions `append_roman_digit` and `append_roman_thousand` with function-level contracts, while removing the verify-stage call-site `where` annotations forbidden by the contract skill.
- Gate result: the final `python3 scripts/check_spec_wellformed.py /home/yangfp/CAV/C/CAV/mid/humaneval/p156_int_to_mini_romank.c --timeout-seconds 120` run returned `well_formed` with `symexec_exit=0`.
- Gate result: definition-only audit on `mid/humaneval/p156_int_to_mini_romank.v` found no forbidden assumptions.
- Gate result: `coqc` compiled `mid/humaneval/p156_int_to_mini_romank.v` successfully with exit code `0`.
