# Issues encountered

## Case
- C program: `verify_20260623_11215221825_p056_correct_bracketing.c` (target function `p056_correct_bracketing`).
- Contract defines `problem_56_spec(l, output) := bool_of output = true <-> angle_balanced l`.
- The C loop tracks `level` and early-returns 0 if it ever drops below 0; final return is 0 if `level != 0` else 1.

## Annotation work
1. Initial run failed with `Lack of assertions in some paths for the loop!` — the `for` loop needed an `Inv Assert`.
2. Added a loop invariant that captures the mathematical state of `level` and the nonnegativity history:
   - `0 <= i <= len`, `n == len`, `brackets == brackets@pre`, `len < INT_MAX`, `Zlength(l) == len`
   - `level == angle_level_upto(i, l)`, `0 <= level`, `level <= i`
   - `angle_nonnegative_prefix(i, l)`
   - propagated `ascii_range(l)`, `problem_56_pre(l)`, char-array nonzero forall, and `CharArray::full(...)`
3. Initially the invariant only had `0 <= level` without `level <= i`; that produced a non-auto `safety_wit_4` (overflow check `level + 1 <= INT_MAX`). Adding `level <= i` together with the existing `i < n < INT_MAX` makes the overflow obligation auto-discharged.
4. Initially I had not propagated `Zlength(l) == len` into the invariant; the manual entail / return obligations need it to relate `angle_balanced l` (defined over `Zlength l`) with the loop counter. Strengthened the invariant accordingly.

## Proof work
- Manual obligations remaining after symexec: `entail_wit_1`, `entail_wit_2_1`, `entail_wit_2_2`, `entail_wit_2_3`, `return_wit_1`, `return_wit_2`, `return_wit_3`.
- Helper lemmas (kept local to `p056_correct_bracketing_proof_manual.v`):
  - `angle_level_upto_0`, `angle_nonnegative_prefix_0`
  - `angle_level_upto_S`: incremental unfolding from `i` to `i + 1`
  - `Znth_app_l_in_bounds`: `Znth i (l ++ [0]) 0 = Znth i l 0` for `0 <= i < Zlength l`
  - `problem_56_pre_Znth`: every element of `l` is `60` or `62`
  - `angle_nonnegative_prefix_extend`: prefix property extends by one step when the new level is nonnegative
  - `angle_delta_60 = 1`, `angle_delta_62 = -1`
- Proof issues fixed during iteration:
  - `entail_wit_2_1` (char neither 60 nor 62) — proved by contradiction via `problem_56_pre`.
  - Bullet mismatches after `entailer!` — entailer sometimes leaves only one residual subgoal once the key equality `Hlev` is in context; restructured proofs accordingly.
  - `return_wit_2` `rewrite` direction was wrong (rewriting `len` to `Zlength l` instead of the reverse); fixed.

## Reference cases examined
- `SeparationLogic/examples/QCP_demos_LLM/eval_proof_manual.v` (structure of manual proofs that combine `pre_process` / `entailer!` / `split_pure_spatial`).
- `SeparationLogic/examples/QCP_demos_human/sortArray_proof_manual.v` (loop-style manual proofs).
- `QCP_examples/QCP_demos_LLM/chars.c` (annotation pattern for a `CharArray::full` loop).

## Outcome
- All annotations, symbolic execution, `proof_auto.v` compilation, `proof_manual.v` (7 manual VC proofs), and `goal_check.v` succeed under the QCP final-check command sequence.
- `run_audit.sh` reports `[audit] SUCCESS`.
