RTE/UB audit:
- The contract requires `0 <= strings_size < INT_MAX`, every source row to be a valid NUL-terminated ASCII byte string with no interior zero, and `Zlength(concat_cstring_rows(rows)) + 1 < INT_MAX`.
- These conditions exclude signed overflow in `total`, `len`, and `k`, guarantee every `strlen(strings[i])` and `memcpy(out + k, strings[i], len)` stays in-bounds, and guarantee the final `out[k] = '\0'` write is within the allocated buffer.

Notes:
- The raw `malloc` call was rewritten to the required typed stub `malloc_char_array(total)`.
- The `memcpy` stub allows copying a prefix from a longer source buffer, which matches NUL-terminated input strings without introducing verify-stage annotations.
- `coqc ../mid/humaneval/p028_concatenate.v` succeeded.
- `check_spec_wellformed` is not available in the current environment (`command -v` and `opam exec -- check_spec_wellformed --help` both failed), so the official well-formedness gate could not be executed here.
- `cc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p028_concatenate.c` succeeded with expected warnings about shadowing the C library builtins `strlen` and `memcpy`.
