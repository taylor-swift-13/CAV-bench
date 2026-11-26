Issue audit:

- The raw reference implementation calls `free_char_array(cur, cur_len, cap)`, but the required helper contract shape is `free_char_array(p, init_size, size)` with `init_size >= size` and ownership over `size` bytes. The generated `mid/humaneval/p086_anti_shuffle.c` normalizes this to `free_char_array(cur, cap, cur_len)` so the helper contract matches the intended “free the allocated buffer after using its initialized prefix” behavior without changing the produced string result.
- RTE/UB audit for `p086_anti_shuffle`:
  - Strengthened the function precondition from `n < INT_MAX` to `n + 1 < INT_MAX` so `cap = n + 1` and all index/count arithmetic remain within `int` range.
  - Retained the standard C-string no-interior-zero precondition on the input buffer.
  - The body assumes the helper stubs satisfy their contracts for allocation, sorting, copying, and deallocation.

Gate results:

- `check_spec_wellformed` could not be executed in this environment on July 19, 2026 because no `check_spec_wellformed` binary or alias is installed on `PATH`.
- `coqc ../mid/humaneval/p086_anti_shuffle.v` passed.
- `cc -fsyntax-only -I../mid/humaneval ../mid/humaneval/p086_anti_shuffle.c` passed with the expected non-fatal warning that the local verification stub `strlen` conflicts with the C library builtin declaration.
