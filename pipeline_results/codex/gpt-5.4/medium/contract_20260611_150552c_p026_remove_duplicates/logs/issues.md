RTE/UB audit:
- Required `0 <= numbers_size < INT_MAX` so loop indices, size counters, and allocator sizes stay within signed-int range.
- No arithmetic on input elements is performed; element values only participate in equality tests and assignments.
- The reference implementation allocated temporary arrays of length `numbers_size` but only initialized prefixes before freeing them. To satisfy the required `free_int_array` full-array contract, the contract-stage rewrite initializes both temporary arrays completely before use.
- The reference implementation returned an array allocated at capacity `numbers_size` while exposing only the logical result length. The contract-stage rewrite computes `output_size`, allocates the final result array at the exact returned size, and then fills it, preserving the observable result while matching a precise postcondition.
- The raw stub section specified `free_int_array(int *array, int size)`, but the reference implementation declared and called a three-argument variant. The contract-stage rewrite normalized the code to the explicit two-argument stub contract from the task statement because the extra argument had no semantic role in the intended ownership transfer.

Gate failures and fixes:
- `opam exec --switch qcp-8.20 -- coqc p026_remove_duplicates.v` passed.
- `opam exec --switch qcp-8.20 -- check_spec_wellformed p026_remove_duplicates.c` failed because the command is not installed in the current environment (`Command not found 'check_spec_wellformed'`), so the runner well-formedness gate could not be completed from this shell.
