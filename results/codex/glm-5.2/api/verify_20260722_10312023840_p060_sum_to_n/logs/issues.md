# Issues Log — p060_sum_to_n

## Case

- **Input C**: `QCP_examples/CAV/verify_20260722_10312023840_p060_sum_to_n/verify_20260722_10312023840_p060_sum_to_n.c`
- **Target function**: `sum_to_n(int n)` — returns `n*(n+1)/2`
- **Contract**: `Require problem_60_pre_z(n) && 1 <= n <= 46340`; `Ensure problem_60_spec_z(n@pre, __return)`
- **Spec (deps)**: `problem_60_spec(n, output : nat) := 2 * output = n * (n+1)`; `problem_60_spec_z` lifts to Z via `Z.to_nat`

## Annotation

The C annotation was already correct and complete — no changes needed. The precondition `1 <= n <= 46340` guarantees no 32-bit overflow (`46340 * 46341 = 2147431940 < INT_MAX`), and the postcondition states the triangular-number identity in natural numbers.

## Symexec

Symexec ran successfully on the first attempt, generating:
- `p060_sum_to_n_goal.v` — 5 safety witnesses + 1 return witness + 1 split goal
- `p060_sum_to_n_proof_auto.v` — 5 safety witnesses (Admitted, QCP auto-generated)
- `p060_sum_to_n_proof_manual.v` — 2 manual obligations (split_goal_1 + return_wit_1)

## Manual proof obligations

1. **`proof_of_sum_to_n_return_wit_1_split_goal_1`** — pure proposition: `problem_60_spec_z n_pre ((n_pre * (n_pre + 1)) ÷ 2)`, which unfolds to `2 * Z.to_nat (n_pre * (n_pre + 1) ÷ 2) = Z.to_nat n_pre * (Z.to_nat n_pre + 1)` in nat.

2. **`proof_of_sum_to_n_return_wit_1`** — separation logic entailment `TT && emp |-- (problem_60_spec_z ...) && emp`. Reduced to the same pure goal via `pre_process; entailer!`.

## Key issue: `÷` is `Z.quot`, not `Z.div`

First attempt used `Z.div_pos` and `Z_div_exact_full_2` (for `Z.div`), but compilation failed because the `sac` scope defines `÷` as `Z.quot` (Euclidean quotient), not `Z.div` (truncated division). Although `3 ÷ 2 = 3 / 2` holds by reflexivity (both compute to 1), `apply Z.div_pos` fails because the terms are syntactically different functions.

**Resolution**: Switched to `Z.quot`-specific lemmas:
- `Z.quot_pos` for `0 <= a ÷ b`
- `Z.quot_mul` for `(a * b) ÷ b = a`

## Proof strategy

1. **Evenness**: `n * (n+1)` is always even (product of consecutive integers). Proved via `Z.Even_or_Odd n_pre`:
   - If `n = 2k`: `n*(n+1) = (k*(2k+1)) * 2`, so `(n*(n+1)) ÷ 2 = k*(2k+1)` by `Z.quot_mul`.
   - If `n = 2k+1`: `n+1 = 2(k+1)`, so `n*(n+1) = ((2k+1)*(k+1)) * 2`, similarly exact.
   - Hence `2 * ((n*(n+1)) ÷ 2) = n * (n+1)`.

2. **Nat/Z conversion**: Used `Nat2Z.inj` to lift the nat equality to Z, then `Nat2Z.inj_mul`, `Nat2Z.inj_add`, and `Z2Nat.id` to simplify `Z.of_nat (Z.to_nat ...)` terms back to Z. Final `lia` matches the goal against the `Hdiv` hypothesis.

## Compilation

Full dependency-ordered chain passed:
1. `deps/p060_sum_to_n.v` ✓
2. `p060_sum_to_n_goal.v` ✓
3. `p060_sum_to_n_proof_auto.v` ✓
4. `p060_sum_to_n_proof_manual.v` ✓
5. `p060_sum_to_n_goal_check.v` ✓

## References consulted

- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/div_test_proof_manual.v` — return witness proof pattern (`pre_process; entailer!`)
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/delta_proof_manual.v` — return witness with `left; pre_process`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md` — entailment proof patterns
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md` — pure goal handling
