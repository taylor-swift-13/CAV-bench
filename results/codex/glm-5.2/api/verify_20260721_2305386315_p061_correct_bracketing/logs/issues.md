# Issues Log — p061_correct_bracketing

## Case Summary

Direct proof verification of `p061_correct_bracketing`, a bracket-matching function
that tracks a `level` counter through a string of `(` (ASCII 40) and `)` (ASCII 41).
Returns 1 if balanced, 0 otherwise. Spec definitions staged read-only in `deps/`.

## Issue 1: QCP annotation syntax — function application requires parentheses

**Symptom**: symexec fatal error at `paren_level_upto i l` inside `Inv Assert`.
**Cause**: QCP annotation syntax requires parenthesised application `paren_level_upto(i, l)`,
not curried `paren_level_upto i l`.
**Fix**: Changed invariant to use `paren_level_upto(i, l)` and `paren_nonnegative_prefix(i, l)`.
**Resolved**: Yes.

## Issue 2: Missing `len < INT_MAX` in loop invariant

**Symptom**: `safety_wit_4` manual VC (`level + 1 <= INT_MAX`) unprovable — `lia`
reported "Cannot find witness" because no upper bound on `len` was available.
**Cause**: The invariant restated `0 <= i && i <= n` but omitted the function-level
precondition `0 <= len && len < INT_MAX`. Without this, `level <= i <= len` cannot
bound `level + 1` by `INT_MAX`.
**Fix**: Added `0 <= len && len < INT_MAX` to the `Inv Assert`, matching the
majorityElement reference pattern that restates range bounds in invariants.
Re-ran symexec; the safety VC then carried `len < INT_MAX` as a precondition.
**Resolved**: Yes.

## Issue 3: `assumption` fails on `>=` branch-condition facts

**Symptom**: `entail_wit_2_2` and `entail_wit_2_3` failed with "No such assumption"
on the `0 <= level'` subgoal.
**Cause**: Branch conditions like `(level - 1) >= 0` use `Z.ge`, which is a
`Definition` wrapping `Z.le`. `assumption` does not unfold it, so it cannot match
the goal `0 <= (level - 1)` which uses `Z.le` directly.
**Fix**: Changed the level-bound subgoal in `entail_wit_2_2` and `entail_wit_2_3`
from `assumption` to `lia`, which normalises `Z.ge`/`Z.le`.
**Resolved**: Yes.

## Issue 4: `return_wit_3` proof structure

**Symptom**: "Unable to unify" error when applying `paren_nonnegative_prefix_fail`
directly after `apply problem_61_spec_0`.
**Cause**: `problem_61_spec_0` changes the goal to `~ paren_balanced l`, but
`paren_nonnegative_prefix_fail` concludes `~ paren_nonnegative_prefix (Zlength l) l`.
Needed to first `intro Hbal`, `unfold paren_balanced`, `destruct` to extract
`Hbal2 : paren_nonnegative_prefix (Zlength l) l`, then apply the fail lemma on
the `False` goal.
**Fix**: Restructured `return_wit_3` proof with the intro/unfold/destruct pattern.
**Resolved**: Yes.

## Helper lib creation

Created `p061_correct_bracketing_lib.v` (the `common_case_formal_lib`) with 12
helper lemmas supporting the 8 manual VCs:
- `paren_delta_le_1`, `paren_delta_40`, `paren_delta_41`, `paren_delta_neq`
- `paren_level_upto_nat_upper`, `paren_level_upto_upper_bound`
- `paren_level_upto_step`
- `Znth_app_cons0`
- `paren_nonnegative_prefix_step`, `paren_nonnegative_prefix_fail`
- `problem_61_spec_1`, `problem_61_spec_0`

All are mathematical property lemmas (no algorithm mirrors, no top-level
`Definition`/`Fixpoint`/`Inductive`/`Notation`/`Axiom`).

## Reference examples consulted

- `QCP_examples/QCP_demos_LLM/majorityElement.c` — invariant pattern with `exists`
  decomposition and restated bounds.
- `QCP_examples/QCP_demos_LLM/chars.c` — CharArray loop invariant syntax.
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_lib.v` — lib file structure.
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v` — `app_Znth1`/
  `app_Znth2` usage and `cancel.` without arguments.

## Final state

- 8 manual VCs all genuinely proven (no `Admitted`, no extra `Axiom`).
- `proof_manual.v` contains only 8 witness `Lemma` proofs.
- Full compile chain: deps → lib → goal → proof_auto → proof_manual → goal_check ✓
- No residual `.tmp`, `.aux`, `.glob` temp files in the case directory.
