# Issue Log — `p144_simplify`

## Closed Issues

### 1. Manual proof could not reference helper library
- **Symptom:** `coqc` failed with `Cannot find a physical path bound to logical path p144_simplify_lib` when compiling `p144_simplify_proof_manual.v`.
- **Root cause:** The helper library `p144_simplify_lib.v` lives in the case directory, but the standalone `coqc` invocation did not include the case directory in the Coq loadpath.
- **Resolution:** Added the correct `-Q` / `-R` flags so that `From SimpleC.EE.CAV.verify_20260627_15032714733_p144_simplify Require Import p144_simplify_lib.` resolves via the `SimpleC.EE` root bound to `SeparationLogic/examples`. The final `run_audit.sh` compile order now finds the library without manual path tweaks.

### 2. `INT_MAX` / `INT_MIN` out of scope in safety proofs
- **Symptom:** Early safety witnesses failed because `INT_MAX` and `INT_MIN` were not visible in the proof context.
- **Root cause:** These constants are defined in `SimpleC.EE.QCP_demos_LLM.IntLib`, which was not imported.
- **Resolution:** Added `Require Import SimpleC.EE.QCP_demos_LLM.IntLib.` to `p144_simplify_proof_manual.v`.

### 3. Loop invariant arithmetic for `parse_digits`
- **Symptom:** Safety witnesses for loop bodies (array indexing, multiplication overflow) and entailment witnesses for invariant preservation were not solvable by `lia` alone.
- **Root cause:** The invariants track `a == parse_digits(sublist(0,i,lx))` etc., but the solver needed explicit facts about how `parse_digits` extends by one digit and how `Znth` behaves on `app l (0::nil)`.
- **Resolution:** Added helper lemmas in `p144_simplify_lib.v`:
  - `parse_digits_nil`
  - `parse_digits_cons_digit`
  - `parse_digits_sublist_step`
  - `Znth_app_null`
  - `parse_digits_z_aux_app`
  These are used by the tactics in `p144_simplify_proof_manual.v` to step the digit accumulator through each loop iteration.

### 4. `fraction_values_safe` bounds needed for overflow safety
- **Symptom:** Multiplication safety witnesses (`a*c`, `b*d`) could not be discharged without knowing the parsed values stay below `46340`.
- **Root cause:** The pre-condition `fraction_values_safe(ax,bx,cn,dn)` provides exactly those bounds, but it had to be destructured and applied explicitly.
- **Resolution:** The `destr_fractions` and `solve_safety` tactics in `p144_simplify_proof_manual.v` unfold `fraction_parts` / `fraction_values_safe` and route the bounds to `lia`.

### 5. Return-value specification
- **Symptom:** Return witnesses needed to show that `1` and `0` satisfy `problem_144_spec(lx,ln,__return)` depending on divisibility.
- **Root cause:** The specification is stated over the parsed values, so the proof must connect `a,b,c,d` to `ax,bx,cn,dn` via the loop invariants and fraction-parts facts.
- **Resolution:** Added `problem_144_spec_intro` helper and used it in both return witnesses, after reducing the loop accumulators to the corresponding `parse_digits` values.

## Known Limitations / Notes

- `p144_simplify_proof_auto.v` contains 38 `Admitted` auto-witness placeholders. These are the witnesses that the automatic tactic batch did not solve; they are intentionally discharged by the corresponding manual lemmas in `p144_simplify_proof_manual.v`. Per project convention, only the manual proof file and the formal spec library are reviewed for residual `Admitted` / `Axiom` in final-check.
- The helper library `p144_simplify_lib.v` is kept as a case-local file rather than being merged into `deps/p144_simplify.v`, because the latter is the generated spec contract and must not be edited as an algorithm mirror.

## Final Status

- `run_audit.sh` completed successfully on the active case.
- `p144_simplify_goal_check.v` compiles.
- No `Admitted` or extra `Axiom` remains in `p144_simplify_proof_manual.v`.
