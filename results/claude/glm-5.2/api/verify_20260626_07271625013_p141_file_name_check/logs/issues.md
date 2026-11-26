# Issues Log

## Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at line 116
- **Root cause**: The while loop counting digits and dots had no `Inv Assert`
- **Fix**: Added loop invariant with `numdigit == digit_count_upto(i, l)`, `numdot == dot_count_upto(i, l)`, range facts, and `CharArray::full` resource

## Issue 2: Resource reclaim failure
- **Symptom**: symexec failed with "Fail to Remove Memory Permission of c3" at return after loop
- **Root cause**: Loop invariant didn't frame local variable stores for `w, c0, c1, c2, c3`
- **Fix**: Added `exists w0 c0v c1v c2v c3v` with variable bindings to the invariant

## Issue 3: Insufficient invariant for return witness
- **Symptom**: return_wit_1 (return 1) couldn't prove `problem_141_spec l 1` because invariant only had `alpha = 1` and `suffix = 1` without the mathematical properties
- **Root cause**: Invariant lacked `is_alpha(Znth(0, l, 0))`, `suffix_ok(l)`, and `5 <= n`
- **Fix**: Added these facts to the loop invariant

## Issue 4: Proof tactics
- **Symptom**: Various Coq proof failures during compilation
- **Root causes and fixes**:
  - `Intros_p` not needed after `pre_process` (which already introduces all pure facts)
  - `Z.of_nat (S (length xs))` not handled by `lia` directly — fixed with `Nat2Z.inj_succ`
  - `sublist_length` requires `;` not `.` for multiple premises
  - `[Znth i l 0]` notation conflict — used `(Znth i l 0 :: nil)` instead
  - `rewrite <- Happ` before `destruct` caused pattern mismatch — used `assert` with `Z.leb_le`/`Z.leb_gt` instead
  - Destruct patterns for `file_name_checks` needed nested brackets due to right-associative `/\`
  - Name conflicts (H1, H4, H5) resolved by using unique names
  - Rewrite direction for `Happ` needed `rewrite <- Happ4` to convert from `l` to `app l (cons 0 nil)`

## Final Status
All 35 manual proof obligations discharged with real proofs. No Admitted or Axiom in proof_manual.v. Full compilation sequence passes.
