RTE/UB audit:

- Added `0 <= strings_size && strings_size < INT_MAX` so the `for` loop index stays in range and `i++` cannot overflow.
- Required `rows_well_formed_12(rows, strings_size)` so each `strings[i]` row has positive length, ends with one NUL byte, has no interior NUL byte, and has `Zlength(row) <= INT_MAX`; this makes each `strlen` call safe and keeps the `(int)` cast in range.
- Replaced the previous empty-case string-literal map encoding with a file-local static C buffer `p012_longest_empty` plus `store_string(p012_longest_empty, nil)`, so the empty return case is modeled without any C-side `string`-typed extern.

Contract repair actions:

- Removed `GlobalStrings`, `LitMap`, and every `Extern Coq` declaration that mentioned the Rocq `string` type; those declarations were the direct cause of the previous `Undefined identifier 'string'` parser failure.
- Rewrote `../mid/humaneval/p012_longest.v` to use only definition-only, list-based predicates: `row_well_formed_12`, `rows_well_formed_12`, and `first_longest_index_12`.
- Kept the `strlen` stub as an explicit contract over builtin `store_string`, matching the raw task requirement.

Gate results in this shell:

- `coqc $(cat _CoqProject) ../mid/humaneval/p012_longest.v` passed.
- `gcc -fsyntax-only ../mid/humaneval/p012_longest.c` passed; the only warning is the expected local verification-stub mismatch against libc `strlen`.
- `check_spec_wellformed` is not installed in the current shell environment (`command -v check_spec_wellformed` fails), and `symexec` / `qcp-mcp` are also unavailable here, so the official QCP wellformed gate could not be rerun locally in this attempt.
