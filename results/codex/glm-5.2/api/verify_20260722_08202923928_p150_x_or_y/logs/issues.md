# Issues Log — p150_x_or_y

## Case
- Program: `p150_x_or_y.c` — primality test; returns `x` if `n` is prime, `y` otherwise.
- Verification mode: direct proof.
- Target function: `p150_x_or_y`.

## Annotation
- C annotation complete with loop invariant:
  `(isp == 1 && no_divisor_below(n, i)) || (isp == 0 && has_small_divisor(n, i))`
- Helper predicates `no_divisor_below` and `has_small_divisor` declared as `Extern Coq` in C, defined mathematically in `p150_x_or_y_lib.v`.
- Symexec runs successfully and produces stable goal/proof_auto/goal_check files.

## Issues Encountered and Resolved

### 1. `Zmod_divide` not found in `sac` scope
- **Symptom**: `Error: The variable Zmod_divide was not found in the current environment.` at `proof_manual.v` line 125 (entail_wit_2_1).
- **Cause**: `Zmod_divide` from `Coq.ZArith.Znumtheory` is not transitively available in the `sac` scope opened in `proof_manual.v`, even though the lib file imports `Znumtheory`.
- **Fix**: Added `mod_zero_divide` lemma to `p150_x_or_y_lib.v` using `Z.div_mod` (which is accessible). Replaced `apply Zmod_divide` with `apply mod_zero_divide` in the proof.

### 2. Duplicate `Hn_nonneg` assertion in entail_wit_2_1
- **Symptom**: `Error: Hn_nonneg is already used.` at line 126.
- **Cause**: Previous model left a duplicate `assert (Hn_nonneg : 0 <= n_pre) by lia.` before the `quot_div_eq` rewrite, redundant with the one already asserted before `rem_mod_eq`.
- **Fix**: Removed the duplicate assertion.

### 3. Wrong number of tactics for `mod_not_zero_not_divide` in entail_wit_2_4
- **Symptom**: `Error: Tactic failure: Incorrect number of goals (expected 2 tactics).` at line 190.
- **Cause**: `mod_not_zero_not_divide` has signature `forall n i, i > 0 -> n mod i <> 0 -> ~ (i | n)`. After `apply`, only 2 subgoals remain (`i > 0` and `n mod i <> 0`), but the proof supplied 3 tactic branches `[lia | lia | exact Hmod]`.
- **Fix**: Changed to `[lia | exact Hmod]`.

### 4. `prime` not found in `sac` scope
- **Symptom**: `Error: The variable prime was not found in the current environment.` at line 206 (return_wit_1).
- **Cause**: `prime` from `Coq.ZArith.Znumtheory` is not transitively exported by `Require Import p150_x_or_y_lib` into the `sac` scope.
- **Fix**: Added `Require Import Coq.ZArith.Znumtheory.` to `proof_manual.v`.

### 5. `apply` could not infer variable `i` for primality lemmas
- **Symptom**: `Error: Unable to find an instance for the variable i.` at line 207 (return_wit_1).
- **Cause**: `has_small_divisor_not_prime` and `no_divisor_below_prime` both quantify over `n` and `i`, but their conclusions (`~ prime n` / `prime n`) only mention `n`. `apply` cannot determine `i` by unification.
- **Fix**: Provided explicit arguments: `apply (has_small_divisor_not_prime n_pre i)` and `apply (no_divisor_below_prime n_pre i)`.

### 6. `intro _` syntax error
- **Symptom**: `Syntax error: [ltac_use_default] expected after [tactic]` at line 209.
- **Cause**: `intro _.` is not accepted in the current Coq 8.20 tactic parser in this context.
- **Fix**: Changed to `intro Hj. reflexivity.` in both return witnesses.

## QCP Division Notation
- C `n/i` translates to Coq `n ÷ i` = `Z.quot` (not `Z.div`).
- C `n%i` translates to Coq `n % i` = `Z.rem` (not `Z.modulo`).
- For `n >= 0, i > 0`: `Z.quot = Z.div` and `Z.rem = Z.modulo`.
- Lib lemmas `quot_div_eq` and `rem_mod_eq` handle the conversion.

## Key Lib Lemmas (p150_x_or_y_lib.v)
- `no_divisor_below n i` — mathematical predicate: no divisor in [2, i).
- `has_small_divisor n i` — mathematical predicate: exists divisor d in [2, i) with d*d <= n.
- `mod_zero_divide` — n mod i = 0 -> (i | n), using Z.div_mod.
- `mod_not_zero_not_divide` — n mod i <> 0 -> ~ (i | n), using Zdivide_mod.
- `le_div_imp_sq_le` — i <= n/i -> i*i <= n.
- `gt_div_imp_sq_gt` — i > n/i -> i*i > n.
- `quot_div_eq` / `rem_mod_eq` — Z.quot/Z.rem to Z.div/Z.modulo conversion.
- `no_divisor_below_prime` — no divisors below i, i*i > n -> prime n.
- `has_small_divisor_not_prime` — has small divisor -> ~ prime n.
- `divides_not_prime` — d | n, 2 <= d < n -> ~ prime n.

## Final State
- All 11 manual VCs proved with genuine proofs (no Admitted).
- Full compilation chain passes: deps -> lib -> goal -> proof_auto -> proof_manual -> goal_check.
- No Admitted or extra Axiom in proof_manual.v or lib.
- proof_manual.v contains only witness theorem proofs (no helper lemmas or forbidden top-level definitions).
- Temporary files (.tmp, .aux) cleaned up.
