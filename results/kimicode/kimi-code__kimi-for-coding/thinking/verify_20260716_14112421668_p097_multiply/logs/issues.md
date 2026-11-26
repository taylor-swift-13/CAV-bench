# p097_multiply verification issues

## Summary
Case: `p097_multiply.c` / function `multiply`. The staged C file already contained a function contract and a helper `abs` function, plus a `case_lib` spec (`problem_97_spec`). Work was limited to discharging the manual proof obligations in `p097_multiply_proof_manual.v` and running the canonical QCP final-check sequence.

## Issues encountered

### 1. `proof_manual.v` contained `Abort.` diagnostics and `Admitted.` target witnesses
After running `symexec`, the generated `p097_multiply_proof_manual.v` had:
- `_split_goal_*` lemmas with `Proof. Abort.` (diagnostics, not target witnesses).
- Four target witness lemmas with `Proof. Admitted.`:
  - `proof_of_abs_return_wit_1`
  - `proof_of_abs_return_wit_2`
  - `proof_of_multiply_safety_wit_1`
  - `proof_of_multiply_return_wit_1`

Resolution: replaced each `Admitted.` with a real proof.

### 2. C `%` operator maps to `Z.rem`, not mathematical `Z.mod`
The generated VC uses the `%` notation for C's remainder operator. In the QCP/Coq context this is `Z.rem`, whereas `mod` is `Z.modulo`. For non-negative dividends (`Z.abs a_pre`, `Z.abs b_pre`) the two coincide, but the proof tactics cannot treat them as definitionally equal.

Manifestations:
- Initial attempts using `Z.mod_bound_pos` produced facts with `mod` that would not unify with the goal's `%`/`Z.rem`.
- `multiply_return_wit_1` required explicit rewrite with `Z.rem_mod_nonneg` before the equality with `problem_97_spec` became provable.

Resolution:
- For `multiply_safety_wit_1`: proved `0 <= Z.abs a_pre % 10 < 10` using `Z.rem_bound_pos_pos`, derived the product bound `0 <= ... <= 81`, and used `Z.le_trans` plus `vm_compute` for the concrete `INT_MIN`/`INT_MAX` comparisons.
- For `multiply_return_wit_1`: substituted `retval`/`retval_2`, then rewrote both `% 10` occurrences to `mod 10` via `Z.rem_mod_nonneg` (using `Z.abs_nonneg` and `10 > 0`), then `reflexivity`.

### 3. `lia` failed on goals involving `Z.rem` and large constants
Even after establishing explicit bounds, the default `lia` tactic reported "Cannot find witness" on the final `INT_MIN <= product <= INT_MAX` goals. This appears to be because `lia` does not fully exploit the `Z.rem` bounds together with the large concrete constants in this context.

Resolution: avoided relying on `lia` for the final transitivity step; used explicit `Z.le_trans` with manually proved intermediate bounds (`0` and `81`) and `vm_compute` for the decidable concrete inequalities.

## Final state
- Canonical symbolic execution succeeded and generated files are present.
- Dependency-ordered final-check sequence passes:
  - `deps/p097_multiply.v`
  - `p097_multiply_goal.v`
  - `p097_multiply_proof_auto.v`
  - `p097_multiply_proof_manual.v`
  - `p097_multiply_goal_check.v`
- `p097_multiply_proof_manual.v` contains no `Admitted.` for target witness lemmas.
- No contract/program mismatch detected.
