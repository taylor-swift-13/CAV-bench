# Issues Log for p092_any_int

## Case Summary
- **Case**: `p092_any_int`
- **Function**: `any_int`
- **Active C**: `QCP_examples/CAV/verify_20260716_1352504477_p092_any_int/verify_20260716_1352504477_p092_any_int.c`
- **Active Coq Dir**: `SeparationLogic/examples/CAV/verify_20260716_1352504477_p092_any_int`
- **Active Logs**: `SeparationLogic/examples/CAV/verify_20260716_1352504477_p092_any_int/logs`

## Issues Encountered

### 1. Missing `lia` tactic in generated proof manual skeleton
**Phenomenon**: After generating the VC files with `symexec`, the first attempt to compile `p092_any_int_proof_manual.v` failed with:
```
Error: The reference lia was not found in the current environment.
```
**Location**: `SeparationLogic/examples/CAV/verify_20260716_1352504477_p092_any_int/p092_any_int_proof_manual.v`
**Root Cause**: The generated skeleton imports `Coq.micromega.Psatz` but does not import `Lia`, so the `lia` tactic is unavailable.
**Resolution**: Added `Require Import Lia.` to `p092_any_int_proof_manual.v`. This is a standard Rocq/Coq library import required for arithmetic reasoning; it does not introduce any forbidden lemma, axiom, or helper declaration.

### 2. Separation-logic goals were not pure arithmetic goals
**Phenomenon**: Direct use of `lia` on `any_int_safety_wit_*_split_goal_*` failed with "Cannot find witness" because these lemmas are separation-logic entailments (`P |-- [| Q |]`), not plain `Prop` goals.
**Location**: Safety witness split goals in `p092_any_int_goal.v`.
**Resolution**: Used `pre_process.` followed by `dump_pre_spatial.` to reduce the spatial entailment to the pure arithmetic goal, then applied `lia`.

### 3. Disjunctions in `problem_92_pre_z` blocked direct `lia` use
**Phenomenon**: `problem_92_pre_z` contains disjunctions `(a_is_int = 0 \/ a_is_int = 1)` combined with arithmetic bounds. `lia` alone could not consume these directly when they appeared inside a conjunction.
**Resolution**: For the non-split safety witnesses (`any_int_safety_wit_7/8/9`), after `entailer!` produced two pure subgoals, used `all: unfold problem_92_pre_z in *; lia.` which lets `lia` see the unfolded bounds.

### 4. `intros` did not automatically unfold `Definition`-style witness lemmas
**Phenomenon**: In split-goal lemmas that are `Definition`s wrapping a `forall ... , P`, plain `intros.` left the goal as the definition name, so subsequent tactics like `right.` failed with "Not an inductive goal with 2 constructors".
**Location**: Return witness split goals (`any_int_return_wit_*_split_goal_1`).
**Resolution**: Explicitly unfolded each witness definition (`unfold any_int_return_wit_*_split_goal_1.`) before `intros.`.

### 5. Proving the `is_int` flags equal 1 in output-1 branches
**Phenomenon**: The hypotheses only state `a_is_int_pre <> 0`, while `problem_92_math_z` requires `a_is_int_pre = 1`. The precondition `problem_92_pre_z` gives `a_is_int_pre = 0 \/ a_is_int_pre = 1`.
**Resolution**: Destructed the precondition and derived `a_is_int_pre = 1` (and similarly for `b`, `c`) using `destruct` and `contradiction` before proving the spec.

### 6. Contradiction style for output-0 branches when an `is_int` flag is 0
**Phenomenon**: `contradiction` did not automatically detect the conflict between `c_is_int_pre = 0` and `c_is_int_pre = 1`.
**Location**: Return witness split goals 5, 6, 7.
**Resolution**: Rewrote the zero-equality into the one-equality hypothesis (`rewrite PreH1 in Hm`) to obtain `0 = 1`, then used `discriminate`.

## Final Status
- Symbolic execution reached end of function.
- All generated Coq files (`goal.v`, `proof_auto.v`, `proof_manual.v`, `goal_check.v`) compile in dependency order.
- No `Admitted.`, `Abort.`, or extra `Axiom` remains in `proof_manual.v` or `deps/p092_any_int.v`.
- No forbidden lemma from `.agents/skills/verification-orchestrator/docs/forbidden-lemma.md` was used.
- Symbolic-execution freshness check passed: regenerating the artifacts produced identical `goal.v`, `proof_auto.v`, and `goal_check.v`.

Final Result: Success
