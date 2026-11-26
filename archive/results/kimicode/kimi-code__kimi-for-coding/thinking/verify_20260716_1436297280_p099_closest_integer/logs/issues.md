# Verification Issues: p099_closest_integer

## Issue 1: symexec binary permission denied
- **Symptom**: First run of `linux-binary/symexec` failed with `Permission denied` (exit code 126).
- **Location**: `linux-binary/symexec`
- **Resolution**: Ran `chmod +x linux-binary/symexec` in the QCP root. Symbolic execution then succeeded and reached end of function `closest_integer`.

## Issue 2: Safety witness proofs need explicit pure-goal split
- **Symptom**: `pre_process.` alone left open goals for `closest_integer_safety_wit_*`; `entailer!` failed with "Cannot find witness" on spatial-pure goals.
- **Root cause**: The generated safety witnesses have conclusions of the form `“P” && “Q”` over local-variable spatial resources. `pre_process` selects the disjunctive branch but does not split the pure conjunction.
- **Resolution**: Used `split_pures.` to separate the two pure conjuncts, then `dump_pre_spatial.` and `lia` after unfolding `problem_99_pre_ratio`. All six safety witnesses (`_1`, `_2`, `_4`, `_6`, `_9`, `_12`) discharged this way.

## Issue 3: Return witness proofs require reducing `round_away_99` branches
- **Symptom**: After `pre_process. entailer!`, the pure subgoals involve `problem_99_spec_ratio = (output = round_away_99 numerator denominator)`, where `round_away_99` is a nested `if` on `Z.rem` sign and magnitude comparisons. `lia` alone cannot reduce the boolean branches.
- **Root cause**: `round_away_99` is defined with `Z.ltb` / `Z.leb` comparisons; each return witness corresponds to one branch determined by the C code's path conditions.
- **Resolution**: For each return witness, asserted the exact boolean values of the relevant `0 <? r`, `r <? 0`, and `denominator <=? ±2*r` comparisons using `Z.ltb_ge`/`Z.ltb_lt`/`Z.leb_gt`/`Z.leb_le`, rewrote them, then `simpl; reflexivity`. All five return witnesses (`_1`..`_5`) discharged.

## Issue 4: `%` scope parsing in proof scripts
- **Symptom**: Writing `numerator_pre % denominator_pre` in a proof was parsed as a scope delimiter, causing "Unknown scope delimiting key denominator_pre".
- **Resolution**: Used `Z.rem numerator_pre denominator_pre` explicitly in proof scripts.

## Final state
- Symbolic execution reaches end of `closest_integer`.
- Dependency-ordered coqc sequence `deps -> goal -> proof_auto -> proof_manual -> goal_check` succeeds.
- `p099_closest_integer_proof_manual.v` contains no `Admitted.`, `Abort.`, `Axiom`, helper lemma, or forbidden top-level declaration.
