# p076_is_simple_power Verification Issues

## Case
- Function: `p076_is_simple_power`
- Source: `QCP_examples/CAV/verify_20260613_12542514870_p076_is_simple_power/verify_20260613_12542514870_p076_is_simple_power.c`
- Coq dir: `SeparationLogic/examples/CAV/verify_20260613_12542514870_p076_is_simple_power`

## Issues Encountered and Resolution

### 1. Missing loop invariant
**Symexec error:**
```
fatal error: Error: Lack of assertions in some paths for the loop!
```
**Fix:** Added a predicate-first loop invariant:
```c
/*@ Inv Assert
    x == x@pre && n == n@pre &&
    1 <= x@pre && 1 <= n@pre && x@pre * n@pre <= INT_MAX &&
    sp_inv(x@pre, n@pre, count, p) &&
    0 <= count && count <= 100 &&
    0 <= p && p <= INT_MAX
*/
```
and a matching pre-return `Assert` capturing the loop-exit disjunction `p > x@pre || count == 100`.

### 2. Function preconditions not propagated into the loop invariant
**VC-proving diagnosis (round 1):** `safety_wit_5`, `entail_wit_2`, and `return_wit_2` were not provable from the symbolic-execution hypotheses because `1 <= x@pre`, `1 <= n@pre`, and `x@pre * n@pre <= INT_MAX` were not present in the loop state.
**Fix:** Strengthened the invariant and the pre-return assertion to repeat the function preconditions. After rerunning `symexec`, all six manual VCs became provable.

### 3. Power-arithmetic reasoning for the return-0 paths
The return-0 witnesses required standard ZArith power lemmas:
- `Z.pow_0_r`, `Z.pow_1_r`, `Z.pow_add_r` for invariant initialization/preservation.
- `Z.pow_le_mono_r` / `Z.pow_le_mono_l` to show that exponents larger than `count` cannot produce `x` when `p > x`, and that `count = 100` forces `n = 1`.
- `vm_compute`-style bounds (`2^100 > INT_MAX`) to close the `count = 100` case.

All reasoning was done inline in the witness proofs; no extra `Axiom`/`Admitted`/helper definitions were introduced.

## Reference Examples Consulted
- `QCP_examples/QCP_demos_LLM/majorityElement.c` and `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v` — predicate-first invariant style and separation-logic proof skeleton.
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — `split_pures` / `dump_pre_spatial` pattern for pure arithmetic subgoals.

## Final Status
- `run_audit.sh` returned 0.
- `p076_is_simple_power_proof_manual.v` contains no `Admitted`, `admit`, `Abort`, or `Axiom`.
- `p076_is_simple_power_goal_check.v` compiles.

Final Result: Success
