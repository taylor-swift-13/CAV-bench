# Contract Issues

- RTE/UB audit: `1 <= number && number <= 1000` excludes division-by-zero and keeps every arithmetic operation defined. `h = (number / 100) % 10`, `t = (number / 10) % 10`, and `o = number % 10` stay in `0..9`; all integer results remain far inside signed-`int` range.
- RTE/UB audit: `malloc_char_array(64)` is required to return a non-null writable `CharArray::undef_full` buffer. `append_roman_thousand` writes at most one byte, each `append_roman_digit` writes at most four bytes, and the helper precondition `pos + 4 < cap` preserves enough space for every branch and for the final trailing `0`.
- Contract note: the emitted `mid` C keeps `append_roman_digit` and `append_roman_thousand` as internal helper functions with their own function contracts, and does not add any verify-stage `Inv`, `Assert`, `which implies`, or `where` annotations.
- Gate result: `python3 scripts/check_spec_wellformed.py /home/yangfp/CAV/C/CAV/mid/humaneval/p156_int_to_mini_romank.c --timeout-seconds 120` returned `well_formed` with `symexec_exit=0`.
- Gate result: definition-only audit on `mid/humaneval/p156_int_to_mini_romank.v` found no forbidden assumptions or proof-only placeholders.
- Gate result: `coqc /home/yangfp/CAV/C/CAV/mid/humaneval/p156_int_to_mini_romank.v` succeeded with exit code `0`.

Final Result: Success
