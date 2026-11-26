RTE/UB audit:
- Required `0 <= array_size < INT_MAX` for allocation size, loop bounds, and index arithmetic.
- Required all input elements to be non-negative, matching the problem statement.
- Required `array_size == 0 || Znth(0, l, 0) + Znth(array_size - 1, l, 0) <= INT_MAX` to rule out signed overflow in the parity test.

Contract-preserving rewrite:
- Replaced "sort ascending then conditionally reverse" with a direction-parameterized `sort_int_array` stub call. This preserves the problem semantics and keeps the contract at function-entry/function-exit level only.

Gate fixes:
- `coqc ../mid/humaneval/p088_sort_array.v` initially failed because the first version of the companion file depended on `Znth`; fixed by rewriting the spec to use self-contained standard-Coq definitions only.
- `check_spec_wellformed` could not be executed in this environment: the command is not available in the active shell or in `opam exec --switch=qcp-8.20 -- ...`.
- Added `cc -fsyntax-only ../mid/humaneval/p088_sort_array.c` as a fallback syntax sanity check for the generated C file.
