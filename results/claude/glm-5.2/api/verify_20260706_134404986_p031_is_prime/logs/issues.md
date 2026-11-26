# Issues Log — p031_is_prime

## Issue 1: Missing `coins_31` module and `problem_31_spec_z` definition

**Phenomenon**: The C annotation `/*@ Import Coq Require Import coins_31 */` referenced a
module `coins_31` that did not exist anywhere in the QCP load path. Additionally, the
staged deps file `deps/p031_is_prime.v` only defined `IsPrime` / `problem_31_spec` for
`nat`, not the Z-level `problem_31_spec_z` declared via `/*@ Extern Coq ... */` and used
in the function contract `Ensure problem_31_spec_z(n@pre, __return)`.

**Root cause**: The deps file was incomplete (missing Z-level spec) and the C annotation
referenced a non-existent import module. The `Extern Coq` directive only provides a type
hint to symexec — it does not generate a Coq definition; the actual definition must come
from the imported module.

**Resolution**:
1. Created `coins_31.v` in the active QCP Coq directory
   (`SeparationLogic/examples/CAV/verify_20260706_134404986_p031_is_prime/coins_31.v`)
   defining:
   - `IsPrime_z : Z -> Prop` — mathematical primality predicate on Z
   - `problem_31_spec_z : Z -> Z -> Prop` — `IsPrime_z n <-> output = 1`
   - Helper lemmas: `rem_zero_div_exact`, `has_small_factor`,
     `no_small_divisor_implies_prime` (adapted from sibling case p024_largest_divisor)
2. Modified the C annotation import from `coins_31` to the fully qualified
   `SimpleC.EE.CAV.verify_20260706_134404986_p031_is_prime.coins_31`
3. Re-ran symexec to regenerate goal/proof_auto/proof_manual files with correct import
4. Compiled `coins_31.v` before the goal file

**Key files**:
- `QCP_examples/CAV/verify_20260706_134404986_p031_is_prime/verify_20260706_134404986_p031_is_prime.c`
- `SeparationLogic/examples/CAV/verify_20260706_134404986_p031_is_prime/coins_31.v`
- `SeparationLogic/examples/CAV/verify_20260706_134404986_p031_is_prime/p031_is_prime_proof_manual.v`

## Issue 2: `rem_zero_div_exact` proof adaptation

**Phenomenon**: The `rem_zero_div_exact` lemma proof from the p024 sibling case failed
with "Found no subterm matching c * b" because `Z.divide b a` destructs to `a = c * b`
(not `a = b * c` as assumed).

**Resolution**: Changed `rewrite <- Hc` to `rewrite Hc` (replacing `a` with `c * b` in
the goal), then `symmetry; apply Z.div_mul; exact Hneq` to prove `c = (c * b) / b`.

## Issue 3: `>=` vs `<=` unification failure

**Phenomenon**: `no_small_divisor_implies_prime` expected `i >= 2` (i.e. `Z.ge i 2`)
but `PreH2 : 2 <= i` (i.e. `Z.le 2 i`) could not be unified directly with `Z.ge i 2`
in the proof context.

**Resolution**: Changed lemma signatures in `coins_31.v` to use `2 <= n` / `2 <= i`
consistently. In the proof, added `assert (Hn_le : 2 <= n_pre) by lia` to convert
`PreH6 : n_pre >= 2` to the expected form.

## Issue 4: `entail_wit_2` split_pures produces 3 goals

**Phenomenon**: The right disjunct of `is_prime_entail_wit_2` has 3 pure conjuncts
(`/\` conjunction, `(i+1-1)^2 <= n_pre`, `i+1 <= 46340`), producing 3 goals after
`split_pures`. The second goal `((i+1-1)^2 <= n_pre)` is provable by `lia` (since
`i+1-1 = i` and `PreH2 : i*i <= n_pre`).

**Resolution**: Added a third `+` bullet with `dump_pre_spatial. lia.` to handle the
middle goal, placed between the `/\` conjunction proof and the `i+1 <= 46340` proof.

## Reference cases consulted

- `QCP_examples/CAV/verify_20260706_1232537327_p024_largest_divisor/` — sibling CAV
  case with identical algorithm structure (trial division primality test), used as
  primary proof pattern reference for `entail_wit_2` and `return_wit` proofs.
- `SeparationLogic/SeparationLogic/IntLib.v` — confirmed `INT_MAX = 2147483647`,
  `INT_MIN = -2147483648`.
- `SeparationLogic/SeparationLogic/CommonAssertion.v` — confirmed `pre_process`,
  `aggressive_pre_process`, `dump_pre_spatial`, `split_pure_spatial`, `split_pures`,
  `cancel` tactic definitions and behavior.

Final Result: Success
