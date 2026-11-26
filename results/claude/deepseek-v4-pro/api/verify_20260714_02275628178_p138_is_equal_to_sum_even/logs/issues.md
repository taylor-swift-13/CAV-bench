# Issues

## Issue 1: Gap between C's `%` (Z.rem) and spec's `mod` (Z.modulo)

**Symptom**: 3 manual proof obligations in proof_manual.v (return_wit_1, return_wit_2, return_wit_3) were `Admitted` after symexec.

**Root cause**: The C code uses `n % 2` which symexec translates to `Z.rem n 2` (truncation toward zero, matching C semantics). The spec `problem_138_spec` uses `n mod 2` which is `Z.modulo n 2` (floor division). These differ for negative dividends, but the condition `= 0` is equivalent for both: both identify even numbers.

**Resolution**: Used `Z.rem_mod_eq_0` lemma from Coq standard library, which states `Z.rem a b = 0 <-> a mod b = 0` for `b <> 0`. This bridges the gap between C modulo and mathematical modulo for the zero-equality case.

**Proof structure**:
- witness_1: `n % 2 <> 0` → `~(8 <= n /\ n mod 2 = 0)` — contradiction from `Z.rem_mod_eq_0`
- witness_2: `n < 8` → `~(8 <= n /\ ...)` — contradiction from `n < 8` vs `8 <= n`
- witness_3: `n >= 8 /\ n % 2 = 0` → `8 <= n /\ n mod 2 = 0` — `Z.rem_mod_eq_0` for the modulo part