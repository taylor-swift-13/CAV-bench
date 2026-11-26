RTE/UB audit:
- `text` is modeled by `CharArray::full(text, n + 1, ...)`, so all reads `text[i]` for `0 <= i < n` are in bounds.
- `n + 1 < INT_MAX` is required so the call `malloc_char_array(n + 1)` satisfies its precondition.
- `j` starts at `0`, increases by at most `n`, and therefore cannot overflow under `n + 1 < INT_MAX`.
- `out[j] = 0` is in bounds because `0 <= j <= n`, so writing within the allocated `n + 1` buffer is safe.

Gate notes:
- `check_spec_wellformed` is not available in the current `PATH`, so the required runner gate could not be executed in this environment.
- `coqc ../mid/humaneval/p051_remove_vowels.v` passed.
- `cc -I../mid/humaneval -fsyntax-only ../mid/humaneval/p051_remove_vowels.c` passed with one expected warning: the stub name `strlen` conflicts with the C compiler's built-in declaration.
