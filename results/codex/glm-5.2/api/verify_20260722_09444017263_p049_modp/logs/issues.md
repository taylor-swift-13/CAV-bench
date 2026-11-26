# Issues Log — p049_modp

## 1. Missing loop invariant

**Symptom:** symexec failed with `Lack of assertions in some paths for the loop!` at the `for` loop.

**Cause:** The C file had no `Inv Assert` annotation for the loop.

**Fix:** Added a loop invariant expressing `out == Zpow(2, i) % p` plus range and `@pre` bridge facts:
- `n == n@pre && p == p@pre`
- `0 <= i && i <= n`
- `2 <= p && p * 2 <= INT_MAX`
- `0 <= out && out < p`
- `out == Zpow(2, i) % p`

The QCP annotation parser translates `Zpow(2, i)` to Coq `2^i` (i.e. `Z.pow 2 i`), which matches the spec's `2^n` from the deps file.

## 2. `mod` keyword not recognized in annotations

**Symptom:** `bison: syntax error, unexpected PT_IDENT` when using `mod` in the invariant.

**Cause:** The annotation parser does not support Coq's `mod` keyword as an infix operator.

**Fix:** Used `%` (C remainder operator) instead, which the parser accepts and translates to Coq's `Z.rem`.

## 3. `Z.rem` vs `Z.modulo` mismatch

**Symptom:** The generated goal uses `%` (=`Z.rem`) for the C `%` operator, while the deps spec uses `mod` (=`Z.modulo`).

**Resolution:** For non-negative operands with positive divisor, `Z.rem a b = Z.modulo a b`. Used `Z.rem_mod_nonneg` in the return VC to bridge the two.

## 4. Multiple goals after `entailer!` for `entail_wit_2`

**Symptom:** After `pre_process. entailer!`, three goals remained: the key math goal plus two range-bound goals.

**Fix:** Handled all three with `+` bullets:
- Goal 1 (math): `Z.mul_rem_idemp_l` + `Z.pow_succ_r`
- Goal 2 (upper bound): `Z.rem_bound_pos` + `lia`
- Goal 3 (lower bound): `Z.rem_bound_pos` + `lia`

## 5. `Z.pow_succ_r` requires `0 <= m`

**Symptom:** `rewrite Z.pow_succ_r` failed silently because the hypothesis `0 <= i` was not discharged.

**Fix:** Used `rewrite Z.pow_succ_r; [ ring | lia ]` to discharge the side condition with `lia`.

## Reference examples consulted

- `QCP_examples/QCP_demos_LLM/simple_arith/add.c` — simple loop invariant pattern
- `QCP_examples/QCP_demos_LLM/simple_arith/gcd.c` — `%` operator and `Zgcd`/`Zabs` externs
- `QCP_examples/QCP_demos_LLM/simple_arith/exgcd.c` — `%` in annotations
- `QCP_examples/QCP_demos_LLM/sum.c` — `Inv Assert` with `for` loops
- `QCP_examples/Applications_human/LiteOS/GetSortLinkNextExpireTime.c` — `Zpow` usage
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v` — proof structure
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/Always_pos_proof_manual.v` — `pre_process`/`entailer!` patterns
