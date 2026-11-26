# Contract Issues

- RTE/UB audit: the precondition models `txt` as a valid null-terminated character array with `0 <= n < INT_MAX`, exact length `Zlength(l) == n`, and no interior zero bytes. Under that precondition, `strlen(txt)` is defined, `txt[n - 1]` is only read when `n > 0`, `txt[n - 2]` is only read when `n > 1`, and the function performs only safe integer comparisons and assignments with no signed-overflow, division, shift, or null-dereference risk.
- Result: `python3 scripts/check_spec_wellformed.py /home/yangfp/CAV/C/CAV/mid/humaneval/p134_check_if_last_char_is_a_letter.c` returned `well_formed` with symexec exit `0`.
- Result: no companion `.v` file was needed because the helper `strlen` stub is fully specified with builtin `CharArray::full` string memory semantics.
