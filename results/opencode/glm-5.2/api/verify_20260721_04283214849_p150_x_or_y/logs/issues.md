# Issues Log — p150_x_or_y

## Case
- Workspace: `verify_20260721_04283214849_p150_x_or_y`
- Target function: `p150_x_or_y` (primality test: return x if n prime, y otherwise)
- Proof type: direct proof

## Issues encountered and resolution

### 1. No loop invariant in original C
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!"
- **Root cause**: The C had no `Inv Assert` for the `for (i=2;i<=n/i;i++)` loop.
- **Fix**: Added predicate-first annotation using `IspState(n, isp, i)` capturing
  the loop invariant: isp=1 ↔ no divisor of n found in [2,i); isp=0 ↔ proper divisor found.
- Created `p150_x_or_y_lib.v` with mathematical definitions `NoDivisorBelow`,
  `HasProperDivisor`, `IspState`.

### 2. QCP uses Z.quot/Z.rem, not Z.div/Z.modulo
- **Symptom**: `assumption` failed to find `i <= Z.div n_pre i` in safety VC proofs.
- **Root cause**: QCP translates C `/` as `Z.quot` (truncated division) and `%` as
  `Z.rem`, not `Z.div`/`Z.modulo` (floored division). Confirmed via `Set Printing All`.
- **Fix**: Changed all lib helper lemmas to use `Z.quot`/`Z.rem` and corresponding
  library lemmas (`Z.quot_rem`, `Z.rem_bound_pos`, `Z.quot_mul`).

### 3. Coq `prime` uses `rel_prime`/`Zis_gcd`, not `Z.divide`
- **Symptom**: `no_divisor_sqrt_prime` proof failed; `prime_divisor_sqrt` lemma
  does not exist in Coq 8.20.
- **Root cause**: `prime n := 1 < n /\ forall k, 1 <= k < n -> rel_prime k n`,
  where `rel_prime a b = Zis_gcd a b 1`. Not directly about `Z.divide`.
- **Fix**: 
  - For `~ prime n` (return y): used `Z.gcd_greatest` + `Z.gcd_unique` to show
    `Z.gcd d n = 1` from `rel_prime`, then `d | 1` with `d >= 2` gives contradiction.
  - For `prime n` (return x): constructed `Zis_gcd k n 1` directly via
    `Zis_gcd_intro`, using `no_sqrt_divisor_all` (quotient argument) to handle
    the case where a common divisor `x` with `|x| >= 2` exists.

### 4. `nia` cannot prove integer-only nonlinear facts
- **Symptom**: `nia` failed on facts like `0 < q` from `n = q * k, n >= 2, k >= 2`.
- **Root cause**: `nia` uses Positivstellensatz over reals; facts true only for
  integers (e.g., `q*k > 0, k > 0 => q > 0`) are not derivable.
- **Fix**: Manual case analysis using `Z.le_gt_cases`, `Z.eq_dec`, and
  `Z.mul_lt_mono_pos_r` for each nonlinear step.

### 5. `lia` cannot be used as a proof term
- **Symptom**: `(lia : 0 <= 1)` in `apply (Z.gcd_unique ... (lia : 0 <= 1) ...)`
  failed with "The variable lia was not found."
- **Fix**: Replaced with `assert (H : ...) by lia` before the `apply`.

### 6. Safety VCs need `split_pures`, not `split_pure_spatial`
- **Symptom**: `split_pure_spatial` failed on safety VCs with "RHS must be
  (pure && spatial) or (spatial && pure)."
- **Root cause**: Safety VC RHS is `pure && pure` (no spatial part).
- **Fix**: Used `split_pures` directly (as in `eval_proof_manual.v` pattern).

### 7. `entailer` tactic not found
- **Symptom**: `entailer` for `emp |-- emp` spatial goal failed.
- **Fix**: Used `cancel emp` instead.

## Key reference examples used
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — annotation style
- `SeparationLogic/examples/QCP_demos_LLM/eval_proof_manual.v` — safety VC proof pattern
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v` — entail/return VC pattern

Final Result: Success
