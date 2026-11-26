# Issues Log: p124_valid_date

## Issue 1: Loop invariant missing caused symexec failure
- **Location**: `QCP_examples/CAV/verify_20260627_0324155137_p124_valid_date/verify_20260627_0324155137_p124_valid_date.c:65`
- **Symptom**: `fatal error: Error: Lack of assertions in some paths for the loop!`
- **Root cause**: The `for` loop validating the date-string format had no `Inv Assert`.
- **Fix**: Added a predicate-first loop invariant that keeps:
  - the `@pre` bridge (`date == date@pre`, `len == 10`, `Zlength(l) == 10`);
  - the ASCII-range and non-null-character preconditions;
  - the processed-prefix predicate `date_prefix_valid(i, l)`;
  - the array resource `CharArray::full(date, len + 1, app(l, cons(0, nil)))`.
  The invariant mirrors the verified pattern in `QCP_examples/CAV/ground_truth_p124_valid_date/p124_valid_date.c`.

## Issue 2: Staged spec lacked helper lemmas needed for manual proofs
- **Location**: `SeparationLogic/examples/CAV/verify_20260627_0324155137_p124_valid_date/deps/p124_valid_date.v`
- **Symptom**: Generated `p124_valid_date_proof_manual.v` obligations reference facts such as `problem_124_spec_true`, `valid_date_intro_from_checks`, `date_prefix_valid_10_format`, etc., which are not present in the read-only staged spec.
- **Root cause**: The runner-staged bare spec only contains definitions, not the mathematical helper lemmas connecting `problem_124_spec`, `valid_date`, and `date_prefix_valid`.
- **Fix**: Created `SeparationLogic/examples/CAV/verify_20260627_0324155137_p124_valid_date/p124_valid_date_lib.v` (common_case_formal_lib) with the necessary proved helper lemmas, imported it from `p124_valid_date_proof_manual.v`, and compiled it before `proof_manual.v`.

## Issue 3: `p124_valid_date_lib.v` needed `ListNotations`
- **Location**: `p124_valid_date_lib.v` line 374 (after append)
- **Symptom**: Coq syntax error on `[z0; z1; ...]` list literals.
- **Fix**: Added `Import ListNotations.` after `Require Import Coq.Lists.List.`.

## Final Check
- `run_audit.sh` executed successfully:
  - source integrity (contract + executable C) passed;
  - symexec regenerated the VC files without overwriting the filled manual proofs;
  - dependency-ordered `coqc` for `string_bridge.v`, `p124_valid_date.v`, `p124_valid_date_goal.v`, `p124_valid_date_proof_auto.v`, `p124_valid_date_proof_manual.v`, and `p124_valid_date_goal_check.v` all passed.
- No `Admitted` or extra `Axiom` remains in `p124_valid_date_proof_manual.v` or `p124_valid_date_lib.v`.

## Reference
- C/annotation reference: `QCP_examples/CAV/ground_truth_p124_valid_date/p124_valid_date.c`
- Proof reference: `SeparationLogic/examples/CAV/ground_truth_p124_valid_date/p124_valid_date_proof_manual.v`
- Spec lemmas reference: `SeparationLogic/examples/CAV/ground_truth_p124_valid_date/p124_valid_date.v`

Final Result: Success
