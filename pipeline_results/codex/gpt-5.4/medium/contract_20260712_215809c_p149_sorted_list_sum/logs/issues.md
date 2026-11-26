RTE/UB audit:
- Required `0 <= lst_size < INT_MAX`.
- Required every input string to satisfy `valid_string`, and strengthened to `string_length(str) + 1 < INT_MAX` so `len + 1` is safe for the copy buffer and loop bounds.
- The contract keeps input strings read-only and allocates fresh output strings, so returned ownership is disjoint from input ownership.

Modeling / rewrite notes:
- Replaced library `qsort` with an explicit insertion-ordered build. The functional effect is unchanged: keep even-length strings and return them ordered by length, then alphabetically on ties.
- Replaced pointer aliasing in the reference implementation with deep copies in the returned array. This preserves the problem's string-content result while avoiding an unsound spec that would duplicate ownership of the same input strings in both input and output arrays.
- Modeled the allocation helpers as total successful stubs (`malloc_char_ptr_array`, `malloc_char_array`). Out-of-memory behavior is intentionally abstracted away in this contract model.

Gate notes:
- `coqc $(cat _CoqProject) ../mid/humaneval/p149_sorted_list_sum.v` passed.
- `check_spec_wellformed ../mid/humaneval/p149_sorted_list_sum.c` could not be executed in this environment because the command is not installed (`/bin/bash: check_spec_wellformed: command not found`).
- `cc -fsyntax-only -I../mid/humaneval ../mid/humaneval/p149_sorted_list_sum.c` succeeded; the only diagnostics were existing warnings from `../mid/humaneval/string.h` shadowing libc builtins.
