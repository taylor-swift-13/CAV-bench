# Issues Log

## Case: p060_sum_to_n (sum_to_n)

### Problem
Function `sum_to_n(int n)` returns `n*(n+1)/2`. Contract requires proving
`problem_60_spec_z(n, __return)` which unfolds to
`2 * Z.to_nat(__return) = Z.to_nat(n) * (Z.to_nat(n) + 1)` (in nat).

### Key Challenges

1. **`÷` is `Z.quot`, not `Z.div`**: In the `sac` scope, `÷` denotes `Z.quot`
   (truncated division) and `%` denotes `Z.rem`, not `Z.div`/`Z.mod`. The
   QCP-generated goal uses `÷` for the C division `n*(n+1)/2`. Standard Coq
   lemmas `Z.div_mod`, `Z.div_le_lower_bound`, `Z.div_exact` use `Z.div`
   (`/` in `Z_scope`) and fail to unify with `÷` goals. Solution: use the
   `Z.quot_*` family (`Z.quot_rem`, `Z.quot_le_lower_bound`, `Z.quot_exact`,
   `Z.quot_mul`, `Z.rem_bound_pos`).

2. **Nat-to-Z conversion**: The spec `problem_60_spec` operates on `nat`, so
   the goal after unfolding is a nat equation involving `Z.to_nat`. Used
   `Nat2Z.inj` to convert to Z, `Nat2Z.inj_mul`/`Nat2Z.inj_add` to distribute,
   then `Z2Nat.id` to simplify `Z.of_nat (Z.to_nat x) = x` for non-negative x.

3. **Evenness of `n*(n+1)`**: Proved via `Z.Even_or_Odd n_pre` case split:
   - If `n = 2k` (even): `n*(n+1) = 2*(k*(2k+1))`, witness `k*(2k+1)`.
   - If `n = 2k+1` (odd): `n+1 = 2*(k+1)`, so `n*(n+1) = 2*((2k+1)*(k+1))`,
     witness `(2k+1)*(k+1)`.
   Then converted `Z.Even` to `x % 2 = 0` via `Z.quot_rem` and `Z.quot_mul`.

### Examples Referenced
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v` — `pre_process` pattern for simple return witnesses.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/div_test_proof_manual.v` — `pre_process; entailer!` pattern for division goals.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v` — `pre_process; entailer!; subst` pattern.

### Resolution
- `proof_of_sum_to_n_return_wit_1_split_goal_1`: pure math proof via
  `Nat2Z.inj` + `Z2Nat.id` + evenness + `Z.quot_exact`.
- `proof_of_sum_to_n_return_wit_1`: `pre_process; entailer!` reduces to pure
  math, then `exact` the split_goal lemma with context hypotheses.

### Final Status
All 5 files compile in dependency order: deps → goal → proof_auto → proof_manual → goal_check.
No `Admitted` or `Abort` in `proof_manual.v`.
