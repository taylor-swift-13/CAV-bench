# Issues Log — p076_is_simple_power

## Case Summary

- **Input C**: `QCP_examples/CAV/verify_20260702_15494424447_p076_is_simple_power/verify_20260702_15494424447_p076_is_simple_power.c`
- **Target function**: `p076_is_simple_power`
- **Proof mode**: direct proof
- **Spec deps**: `SeparationLogic/examples/CAV/verify_20260702_15494424447_p076_is_simple_power/deps/p076_is_simple_power.v` (read-only)

## Annotation Work

The C file arrived with function-level `Require`/`Ensure` already filled (contract frozen by runner audit).
The only missing verification annotation was the loop invariant for the `while (p<=x && count<100)` loop.

The deps file pre-defines:
- `is_simple_power_spec (x n r : Z) : Prop := r <> 0 <-> (exists k : nat, x = n ^ Z.of_nat k)`
- `sp_inv (x n count p : Z) : Prop := 0 <= count /\ p = n ^ count /\ (forall k : Z, 0 <= k < count -> n ^ k <> x)`

Added `Inv Assert` before the while loop:
```c
/*@ Inv Assert
    1 <= x && x <= INT_MAX &&
    1 <= n && n <= INT_MAX &&
    x * n <= INT_MAX &&
    x == x@pre && n == n@pre &&
    sp_inv(x, n, count, p)
*/
```

The invariant carries precondition range facts (for overflow safety), `@pre` bridges (to connect
Ensure's `x@pre`/`n@pre`), and the mathematical invariant `sp_inv` which tracks `p = n^count`
and that no `n^k = x` for `k < count`.

## Manual VCs (6 total, all proven)

1. **safety_wit_5** — overflow check for `p = p * n`.
   - Need: `p * n_pre <= INT_MAX` and `INT_MIN <= p * n_pre`.
   - From `sp_inv`: `p = n_pre^count`, `0 <= count`. Derive `1 <= p` via `Z.pow_pos_nonneg`.
   - `p <= x_pre` and `0 <= n_pre` give `p * n_pre <= x_pre * n_pre <= INT_MAX` (via `nia`).
   - `1 <= p` and `1 <= n_pre` give `1 <= p * n_pre > INT_MIN` (via `nia`).

2. **entail_wit_1** — loop entry: precondition to `sp_inv(x, n, 0, 1)`.
   - `0 <= 0` trivial; `1 = n^0` by `Z.pow_0_r`; `forall k, 0 <= k < 0 -> ...` vacuously true.

3. **entail_wit_2** — loop preservation: `sp_inv(x, n, count, p)` to `sp_inv(x, n, count+1, p*n)`.
   - `0 <= count+1` from `0 <= count`.
   - `p*n = n^(count+1)` via `Z.pow_succ_r` and `ring`.
   - `forall k < count+1`: split `k < count` (from old invariant) vs `k = count` (from `p <> x`).

4. **return_wit_1** — `return 0` when `p > x`: prove `is_simple_power_spec(x, n, 0)`.
   - Need: `forall k:nat, x <> n^(Z.of_nat k)`.
   - Case `Z.of_nat k < count`: from `sp_inv`, `n^(Z.of_nat k) <> x`. Contradiction with `x = n^(Z.of_nat k)`.
   - Case `Z.of_nat k >= count`: `n^count = p > x = n^(Z.of_nat k)`, but `n^count <= n^(Z.of_nat k)`
     by `Z.pow_le_mono_r` (monotonicity). Contradiction via `lia`.

5. **return_wit_2** — `return 0` when `count >= 100`: prove `is_simple_power_spec(x, n, 0)`.
   - Case `n = 1`: `n^k = 1` for all k. From `sp_inv` (k=0 < count): `1 <> x`. Contradiction.
   - Case `n >= 2`: `n^count >= 2^count >= 2^100 > INT_MAX >= x >= p = n^count`. Contradiction.
   - Key arithmetic: `2^100 > INT_MAX` proven by `nia` (INT_MAX = 2147483647 = 2^31 - 1).

6. **return_wit_3** — `return 1` when `p == x`: prove `is_simple_power_spec(x, n, 1)`.
   - `1 <> 0` is true, so need `exists k:nat, x = n^(Z.of_nat k)`.
   - Take `k = Z.to_nat count`. `Z.of_nat k = count` by `Z2Nat.id` (since `0 <= count`).
   - `x = p = n^count = n^(Z.of_nat k)` by `congruence`.

## Issues Encountered and Resolved

1. **`dump_pre_spatial` on conjunction goal**: safety_wit_5 post is a pure conjunction `"A" && "B"`
   with no spatial part. `dump_pre_spatial` failed directly; fixed by using `split_pures` first,
   then `dump_pre_spatial` on each subgoal.

2. **`apply Z.pow_pos_nonneg` mismatch**: `Z.pow_pos_nonneg` gives `0 < n^k` but the goal needed
   `1 <= n^k`. Fixed by using `pose proof (Z.pow_pos_nonneg ...) as Hpos; lia` to convert `0 < x`
   to `1 <= x`.

3. **`match goal with H:` naming conflict**: `pre_process` names the first hypothesis `H`, so
   `match goal with H: sp_inv ...` conflicted. Fixed by using `Hsp` as the match variable name.

4. **`intro [k Hk]` syntax not supported**: Coq in this environment doesn't support destructuring
   patterns in `intro`. Fixed by splitting into `intro Hex. destruct Hex as [k Hk].`

5. **`Z.of_nat_ge_0` not found**: The correct lemma name is `Nat2Z.is_nonneg`.

6. **`>=` notation doesn't match `<=` conclusion of `Z.pow_le_mono_r`**: `apply` couldn't unify
   `2 ^ count >= 2 ^ 100` with `a ^ b <= a ^ c`. Fixed by stating assertions as `2 ^ 100 <= 2 ^ count`
   (using `<=` instead of `>=`).

7. **`rewrite Z2Nat.id by exact Hc` syntax error**: The `by` clause with `exact` wasn't parsed
   correctly. Fixed by using `rewrite (Z2Nat.id count Hc)` to provide the proof directly.

8. **`intro _` syntax issue**: Replaced with `intro Hdummy` to avoid parser issues.

## Reference Examples Used

- `QCP_examples/QCP_demos_LLM/simple_arith/Always_pos.c` — loop invariant with `Extern Coq` predicate
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c` — simple loop invariant with pure facts
- `QCP_examples/QCP_demos_LLM/sum.c` — `Inv Assert` with `Extern Coq` and `split_pure_spatial`/`split_pures`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/Always_pos_proof_manual.v` — proof patterns for
  `pre_process`, `split_pure_spatial`, `cancel`, `dump_pre_spatial`, `unfold`, `lia`

## proof_auto.v Admitted

`p076_is_simple_power_proof_auto.v` has 8 `Admitted` proofs (safety_wit_1, 2, 3, 4, 6, 7, 8, 9).
These are QCP-generated auto proofs for simple range-check safety VCs. Per CAV verify skill rules,
`*_proof_auto.v` is tool-generated output that must not be edited; its `Admitted` items are identified
but not modified. `goal_check.v` compiles successfully with these as axioms.

## Final State

- Annotation: `Inv Assert` with `sp_inv` added to while loop.
- symexec: ran successfully, generated files are current.
- proof_manual.v: all 6 manual VCs proven with real proofs, no `Admitted`, no extra `Axiom`.
- Full coqc chain: deps → goal → proof_auto → proof_manual → goal_check all compile.
- run_audit.sh: SUCCESS.

Final Result: Success

Final Result: Success

Final Result: Success
