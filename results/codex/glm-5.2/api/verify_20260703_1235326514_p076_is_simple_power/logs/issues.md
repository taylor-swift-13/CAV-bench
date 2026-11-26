# Issues — p076_is_simple_power

## Case summary
- Target function: `p076_is_simple_power(int x, int n)` — returns 1 if `x` is a
  power of `n` (i.e. `n^k = x` for some natural `k`), else 0.
- Contract (unchanged): `Require 1 <= x && x <= INT_MAX && 1 <= n && n <= INT_MAX
  && x * n <= INT_MAX && emp` / `Ensure is_simple_power_spec(x@pre, n@pre,
  __return) && emp`.
- Deps lib `p076_is_simple_power.v` (read-only) defines `is_simple_power_spec`,
  `sp_inv`, `problem_76_pre`.

## Issue 1 — missing loop invariant
- **Symptom:** the staged C file declared `sp_inv` as `Extern Coq` but the
  `while` loop had no `Inv Assert`.  Symexec without an invariant cannot
  discharge the loop.
- **Fix:** added an `Inv Assert` before the `while`:
  `x == x@pre && n == n@pre && 1 <= n && x <= INT_MAX && x * n <= INT_MAX
  && 1 <= p && sp_inv(x, n, count, p)`.
- The `x == x@pre`/`n == n@pre` bridges are required so that symexec unifies
  the current `x`/`n` with `x@pre`/`n@pre` in the postcondition
  (`is_simple_power_spec(x@pre, n@pre, __return)`).  Without them the return
  witnesses had unconstrained `x_pre`/`n_pre`.
- The range facts `1 <= n`, `x <= INT_MAX`, `x * n <= INT_MAX`, `1 <= p` are
  carried into loop-body witnesses (safety_wit_5, return_wit_1/2) because the
  function precondition is only available at loop entry, not inside the loop.

## Issue 2 — manual VC proof structure
- **Manual obligations (proof_manual.v):**
  1. `safety_wit_5` — overflow of `p = p*n`.  Solved by `pre_process` (nia).
  2. `entail_wit_1` — invariant init `sp_inv(x,n,0,1)`: `n^0 = 1`, vacuous
     universal.  Uses `Z.pow_0_r`.
  3. `entail_wit_2` — invariant preservation `sp_inv(x,n,count+1,p*n)`:
     `p*n = n^(count+1)` via `Z.pow_succ_r`; universal extended using
     `p <> x` for the `k = count` case.
  4. `return_wit_3` — `p == x` ⇒ `exists k, x = n^Z.of_nat k`.  Witness
     `Z.to_nat count`, conversion via `Z2Nat.id`.
  5. `return_wit_1` — `p > x` ⇒ `~(exists k, x = n^Z.of_nat k)`.  Contrapositive
     of `Z.pow_le_mono_r` (base `0 < n`) gives `count > k`; invariant then
     contradicts `x = n^k`.
  6. `return_wit_2` — `count >= 100` ⇒ `~(exists k, x = n^Z.of_nat k)`.
     Case split `n >= 2` vs `n = 1`:
       - `n >= 2`: `n^count >= n^100 >= 2^100 > INT_MAX >= x`, but
         `n^count = p <= x` — contradiction (`vm_compute` for `2^100 > INT_MAX`).
       - `n = 1`: invariant with `k=0` gives `1 <> x`; `x = 1^k = 1` —
         contradiction (`1^k = 1` via `Z2Nat.id` + `Nat2Z.inj_pow` +
         `Nat.pow_1_l`).
- **Tactic pattern:** `intros; repeat (split_pure_spatial || split_pures);
  all: Intros_p …; all: try cancel; all: try (dump_pre_spatial; lia/nia)`,
  then handle the remaining `sp_inv` / `is_simple_power_spec` goal after
  `dump_pre_spatial`.
- **Key lemma fixes during iteration:**
  - `apply Z.pow_0_r` needed `symmetry` (goal is `1 = n^0`, lemma is `n^0 = 1`).
  - `Z.succ count` is convertible to `count + 1`, so `f_equal. lia.` left no
    goal for `lia` — replaced with `reflexivity`.
  - `intro _.` parse error — replaced with `intros _.`.
  - `Z.le_gt_dec` not found — use `Z_le_gt_dec`.
  - `(lia)` as a term needs `ltac:(lia)`.
  - `count >= 100` (`Z.ge`) not convertible to `100 <= count` (`Z.le`) — pass
    `ltac:(lia)` for that argument.
  - `count > k` (`Z.gt`) not convertible to `k < count` (`Z.lt`) — use `lia`.

## Final state
- Symexec reaches end of function; all 5 coqc stages (deps, goal, proof_auto,
  proof_manual, goal_check) compile.
- `proof_manual.v` contains exactly 6 witness lemmas, no `Admitted`, no
  `Axiom`, no helper `Definition`/`Fixpoint`/`Inductive`/`Notation`.
- Deps lib unchanged (read-only).  Contract and executable C unchanged
  (audit source-integrity check passes).
- run_audit.sh reports SUCCESS.

Final Result: Success
