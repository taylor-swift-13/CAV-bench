# Issues

- Initial symexec failed at the odd-digit scan loop because loop assertions were missing.
- VC checking later found missing stable facts: `value == value@pre` on scan assertions and `x_size < INT_MAX` in the output loop invariant.
- VC proving found an unprovable heap-shape VC caused by an inner full assertion after `u = 0`; removing that redundant assertion fixed local store ownership.
- Final remaining `value`/`value_pre` mismatch was fixed by adding `value == value@pre` to the assertion before `num = num / 10`.

Resolution: annotation was refined with predicate-first invariants using existing staged spec predicates, symexec was refreshed, manual witness proofs were completed, and final coqc passed.
