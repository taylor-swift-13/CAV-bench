RTE/UB audit:
- Added `0 <= n && n <= 178956969` so `n + 1`, `12 * (n + 1) + 1`, loop indices, and the `malloc_char_array` size argument stay within signed-`int` range.
- Modeled the return buffer as an initialized string prefix plus an uninitialized suffix:
  `CharArray::full(__return, Zlength(string_sequence_chars(n)) + 1, app(string_sequence_chars(n), cons(0, nil))) *
   CharArray::undef_seg(__return, Zlength(string_sequence_chars(n)) + 1, 12 * (n + 1) + 1)`.
- Kept the required non-zero side condition for all non-terminator characters in the returned C string.

Gate notes:
- `coqc ../mid/humaneval/p015_string_sequence.v` passed.
- `check_spec_wellformed` is not installed in the current environment (`opam exec -- check_spec_wellformed ...` returned `Command not found`), so that gate could not be executed here.
