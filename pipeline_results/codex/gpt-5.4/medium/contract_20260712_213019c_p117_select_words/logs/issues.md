RTE/UB audit:
- Added `0 <= n && n < INT_MAX` and `string_length(chars) < INT_MAX` to keep all loop indices, counters, and copied word lengths within signed-int range.
- Restricted the logical input model to letters and spaces via `LettersAndSpaces(chars)`, matching the problem statement and justifying the `strchr(vowels, s[i])` call shape.

Verification-friendly rewrite:
- Replaced the original grow-with-`realloc` implementation by a two-pass exact-allocation implementation.
- Replaced `malloc`/`realloc` failure branches with total allocation stubs `malloc_char_ptr_array` and `malloc_char_array` so the contract can state the intended mathematical result rather than partial-output-on-OOM behavior.
- Replaced `memcpy` with an explicit copy loop to avoid an extra stub and keep the companion spec focused on string/word semantics.

Gate fixes/results:
- No pre-existing `../mid/humaneval/p117_select_words.c` or `.v` file was present; both were created.
- `coqc $(tr '\n' ' ' < _CoqProject) ../mid/humaneval/p117_select_words.v` passed.
- `check_spec_wellformed ../mid/humaneval/p117_select_words.c` could not be executed because `check_spec_wellformed` is not available in the current PATH/opam bin set.
