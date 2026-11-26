# Issues Log: p131_digits

## Case
- **Input C**: `QCP_examples/CAV/verify_20260720_22320717462_p131_digits/verify_20260720_22320717462_p131_digits.c`
- **Target function**: `p131_digits`
- **Coq dir**: `SeparationLogic/examples/CAV/verify_20260720_22320717462_p131_digits`

## Annotation

The C program computes the product of odd digits of a positive integer n, returning 0 if all digits are even. The spec uses a fuel-based recursive function `tail_odd_prod_fuel` and `digits_state` to model the computation.

### Loop invariant added
```c
/*@ Inv Assert
    0 <= n &&
    1 <= prod &&
    0 <= has && has <= 1 &&
    1 <= n@pre &&
    tail_odd_prod(n@pre) <= INT_MAX &&
    digits_state(n, prod, has) == digits_state(n@pre, 1, 0)
*/
```

Key design decisions:
- `digits_state(n, prod, has) == digits_state(n@pre, 1, 0)` is the core logical property: continuing from the current state gives the same result as the full computation.
- `1 <= n@pre` and `tail_odd_prod(n@pre) <= INT_MAX` are carried from the precondition for the return witnesses and overflow safety witness.
- `0 <= has && has <= 1` constrains the flag for the base case proof.

## Manual VCs

5 manual VCs in `p131_digits_proof_manual.v`:

1. **safety_wit_12**: Overflow check for `prod *= d` (odd digit). Proved using:
   - Fuel sufficiency lemma (well-founded induction on Z via `well_founded_ltof`)
   - Step lemma (odd digit case): `digits_state n prod has = digits_state (Z.quot n 10) (prod * Z.rem n 10) 1`
   - Monotonicity lemma: `prod <= digits_state n prod 1` for `n >= 0, prod >= 0`
   - Chain: `prod * d <= digits_state(n/10, prod*d, 1) = digits_state(n, prod, has) = digits_state(n_pre, 1, 0) = tail_odd_prod(n_pre) <= INT_MAX`

2. **entail_wit_2_1**: Loop invariant preservation (odd digit). Key: step lemma connecting `digits_state(n, prod, has)` to `digits_state(n/10, prod*d, 1)`.

3. **entail_wit_2_2**: Loop invariant preservation (even digit). Key: step lemma connecting `digits_state(n, prod, has)` to `digits_state(n/10, prod, has)`.

4. **return_wit_1**: Postcondition at `return prod` (has != 0). Base case: `digits_state(0, prod, 1) = prod`.

5. **return_wit_2**: Postcondition at `return 0` (has == 0). Base case: `digits_state(0, prod, 0) = 0`.

## Key proof techniques

- **Fuel sufficiency lemma**: Proved by well-founded induction on Z using `well_founded_ltof Z (fun n => Z.to_nat n)`. Shows that extra fuel beyond `Z.to_nat n` doesn't change the result of `tail_odd_prod_fuel`.
- **Zodd_rem lemma**: Used to connect `Z.odd d` (defined as a match on Z structure) with `Z.rem d 2` for parity checking.
- **Z.quot_rem + lia**: Used to prove `Z.quot n 10 < n` for `n >= 1` via the quotient-remainder equation.
- All helper lemmas inlined as `assert` within witness proofs (no top-level helper definitions in proof_manual.v).

## Issues encountered and resolved

1. **`Inv Assert` placement**: Initial placement after `while` keyword caused parse error. Fixed by placing before `while`.
2. **`split_pure_spatial` on safety VC**: Safety VC conclusion is pure-only (no spatial part). Used `split_pures` directly instead.
3. **`Z.eqb_false`/`Z.odd_rem` not found**: Coq 8.20 uses `Zodd_rem` (no dot) for the Z.odd/Z.rem connection.
4. **`Nat.pred` not handled by `lia`**: Added explicit rewrite `Nat.pred x = x - 1` using `destruct` + `simpl` + `lia`.
5. **`Z.to_nat n = 0` not derivable by `lia`**: Used `Z2Nat.inj_lt` to establish `Z.to_nat n > 0` from `n > 0`.
6. **Nonlinear arithmetic**: Used `nia` for products like `prod * Z.rem n 10`.
7. **Name conflicts**: Helper lemma `assert` names needed to be unique within each proof scope.

## Reference cases consulted
- `QCP_examples/CAV/verify_20260720_2137554148_p104_unique_digits/` - digit processing with fuel-based recursion and well-founded induction.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v` - Z.quot/Z.rem lemma patterns.
