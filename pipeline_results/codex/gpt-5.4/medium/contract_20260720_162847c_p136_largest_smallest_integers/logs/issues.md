# Contract Issues

- Rebuilt `../mid/humaneval/p136_largest_smallest_integers.c` from scratch because the target file was missing and prior retries had not reached the wellformed gate.
- Removed all verify-stage annotation forms by keeping only function-level `Require`/`Ensure` contracts.
- Kept root verification headers as bare includes: `verification_stdlib.h`, `verification_list.h`, `int_array_def.h`, `char_array_def.h`.
- RTE/UB audit:
  - `0 <= lst_size < INT_MAX` prevents loop-counter overflow for `i`.
  - Array reads are guarded by `0 <= i < lst_size` via the `for` loop and `Zlength(lv) == lst_size`.
  - Comparisons and assignments on `int` values do not introduce arithmetic overflow here.
  - Stub allocation calls are specified to return non-null fresh writable storage.
- Gate results:
  - `coqc ../mid/humaneval/p136_largest_smallest_integers.v` passed.
  - Definition-only scan passed: no `Axiom`/`Hypothesis`/`Parameter`/`Conjecture`/`Variable`/`Admitted`/`admit`/`Abort`.
  - `cc -fsyntax-only p136_largest_smallest_integers.c` passed.
  - `check_spec_wellformed` could not be run in this shell because the command is not installed or not on `PATH`.
