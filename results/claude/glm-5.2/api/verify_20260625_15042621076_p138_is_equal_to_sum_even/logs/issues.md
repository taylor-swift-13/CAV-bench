# Issues Log — p138_is_equal_to_sum_even

## Case Summary

- Target function: `p138_is_equal_to_sum_even`
- Program: Checks if `n` can be written as the sum of exactly 4 positive even numbers.
  - C code: `if (n%2==0 && n>=8) return 1; return 0;`
- Contract spec (`problem_138_spec`): `r <> 0 <-> 8 <= n /\ n mod 2 = 0`
  - `r <> 0` means true (can be expressed as sum of 4 positive even numbers).
  - The sum of 4 positive even numbers is even and >= 2+2+2+2 = 8, so the spec is correct.

## Annotation Analysis

- The annotation was already correct in the staged C file. No annotation changes were needed.
- `Require`: `INT_MIN <= n && n <= INT_MAX && emp` — standard int range.
- `Ensure`: `problem_138_spec(n@pre, __return) && emp` — matches the contract spec.
- No loops, no arrays, no function calls — simple if-then-return structure.
- The deps file `p138_is_equal_to_sum_even.v` defines `problem_138_pre` and `problem_138_spec` as mathematical predicates (not algorithm mirrors).

## Symexec

- symexec ran successfully on the first attempt, generating:
  - `p138_is_equal_to_sum_even_goal.v` — 7 safety witnesses + 3 return witnesses
  - `p138_is_equal_to_sum_even_proof_auto.v` — safety witnesses (Admitted, normal QCP output)
  - `p138_is_equal_to_sum_even_proof_manual.v` — 3 return witnesses (manual proof burden)
  - `p138_is_equal_to_sum_even_goal_check.v` — final check module

## Manual Proof Obligations

Three return witnesses needed manual proofs:

1. **return_wit_1**: `n % 2 <> 0` (odd n) → `problem_138_spec n 0`
   - Spec unfolds to `0 <> 0 <-> (8 <= n /\ n mod 2 = 0)`, which is `~(8 <= n /\ n mod 2 = 0)` since `0 <> 0` is False.
   - From `Z.rem n 2 <> 0` (C `%`), derive `Z.modulo n 2 <> 0` via `Z.rem_divide`/`Z.mod_divide` equivalence through `Z.divide`.
   - Contradiction with `n mod 2 = 0`.

2. **return_wit_2**: `n < 8` and `n % 2 = 0` → `problem_138_spec n 0`
   - Same spec: `~(8 <= n /\ n mod 2 = 0)`.
   - From `n < 8`, `8 <= n` is false. Contradiction via `lia`.

3. **return_wit_3**: `n >= 8` and `n % 2 = 0` → `problem_138_spec n 1`
   - Spec unfolds to `1 <> 0 <-> (8 <= n /\ n mod 2 = 0)`, which is `8 <= n /\ n mod 2 = 0` since `1 <> 0` is True.
   - `8 <= n` from `n >= 8` (via `lia`).
   - `Z.modulo n 2 = 0` from `Z.rem n 2 = 0` via `Z.rem_divide`/`Z.mod_divide` equivalence.
   - Backward direction (`P -> 1 <> 0`) proven by `discriminate` since 1 ≠ 0 in Z.

## Key Technical Issue

The C `%` operator maps to `Z.rem` in the symexec `sac` scope, while the spec uses `Z.modulo` (Coq Euclidean `mod`). These differ for negative odd numbers (`Z.rem (-3) 2 = -1`, `Z.modulo (-3) 2 = 1`), but both are zero iff n is even. The bridge uses `Z.rem_divide` and `Z.mod_divide` lemmas, both of which connect to `Z.divide`:
- `Z.rem n 2 = 0 <-> (2 | n)` 
- `Z.modulo n 2 = 0 <-> (2 | n)`

## Compilation

All 5 steps of the final-check sequence compiled successfully:
1. deps/p138_is_equal_to_sum_even.v ✓
2. p138_is_equal_to_sum_even_goal.v ✓
3. p138_is_equal_to_sum_even_proof_auto.v ✓
4. p138_is_equal_to_sum_even_proof_manual.v ✓
5. p138_is_equal_to_sum_even_goal_check.v ✓

No Admitted or extra Axiom in proof_manual.v.
