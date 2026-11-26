RTE/UB audit:
- `strlen(file_name)` requires a NUL-terminated buffer with no interior zero before index `n`; this is enforced by the function precondition.
- `file_name[0]` is only read after `n >= 5`, because the function returns immediately when `n < 5`.
- `file_name[n - 4]` through `file_name[n - 1]` are only read when `n >= 5`, so the indices stay within `[0, n)`.
- The loop index `i` starts at `0`, is guarded by `i < n`, and increments by `1`; with `n < INT_MAX`, `i += 1` cannot overflow before loop exit.
- `numdigit` and `numdot` each increase by at most `n`, so with `n < INT_MAX` neither counter overflows.

Gate results:
- `coqc ../mid/humaneval/p141_file_name_check.v`: passed.
- `gcc -fsyntax-only ../mid/humaneval/p141_file_name_check.c`: passed with a builtin `strlen` warning only; this does not affect the QCP stub contract.
- `check_spec_wellformed`: runner command not available in the current environment (`opam exec --switch qcp-8.20 -- check_spec_wellformed ...` returned `Command not found`).
