# Issues

## Case: p013_greatest_common_divisor

### Status: All issues resolved

No blocking issues. All manual proof obligations are genuinely discharged.

### Key challenges encountered during proof development

1. **`%` is `Z.rem`, not `Z.modulo`**: The C modulo operator `%` maps to Coq's `Z.rem` (remainder truncated toward zero), not `Z.modulo`. Lemmas like `Z.gcd_mod` and `Z.mod_pos_bound` work with `Z.modulo`, requiring the use of `Z.gcd_rem` and `Z.rem_nonneg` instead. Additionally, `Z.rem_mod_nonneg` was needed to convert between `Z.rem` and `Z.modulo` for divisibility proofs.

2. **`lia` cannot handle `mod`/`rem`**: The `lia` tactic (linear integer arithmetic) cannot reason about modulo/remainder operations. Explicit proofs using `Z.rem_nonneg`, `Z.le_lteq`, and case analysis were required.

3. **`a > 0` vs `0 < a` syntactic mismatch**: Coq distinguishes `a > 0` (Gt) from `0 < a` (Lt). The lemma `Z.gt_lt` was needed to convert between these forms when applying lemmas like `Z.divide_pos_le` which expect `0 < m`.

4. **`Zgcd` vs `Z.gcd`**: The `Zgcd` notation is defined in `IntLib.v` as `Z.gcd`. All gcd-related lemmas from Coq's standard library use `Z.gcd` directly.

### Annotation quality assessment

The annotation uses:
- `problem_13_pre` and `problem_13_spec` as mathematical specifications (predicate-first approach)
- `Zgcd` for the GCD mathematical concept
- Loop invariant expressing the invariant property `Zgcd(a, b) == Zgcd(a@pre, b@pre)`

This is a proper predicate-first annotation with mathematical definitions, not an algorithm mirror.
