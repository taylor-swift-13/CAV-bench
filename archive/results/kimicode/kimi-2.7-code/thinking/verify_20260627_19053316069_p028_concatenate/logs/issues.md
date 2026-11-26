# Issues Log: p028_concatenate

## Issue 1: Missing loop invariants caused symexec failure
- **Symptom**: Initial `symexec` failed with:
  ```
  fatal error: Cannot derive the precondition of function strlen for spec (null) in .../verify_20260627_19053316069_p028_concatenate.c:57:8
  ```
- **Root cause**: The staged C file only contained the function contract; both loops lacked `Inv Assert` and the intermediate assertions required to expose each row as a `store_string` / `CharArray::full` resource for `strlen`/`memcpy`.
- **Fix**: Added the complete predicate-first annotation (loop invariants, row-split/merge assertions, `total_prefix_state_28`, `copy_prefix_state_28`) by adapting the verified reference case `QCP_examples/CAV/verify_20260623_dlc_p028_concatenate/verify_20260623_dlc_p028_concatenate.c`. The function contract and executable C body were preserved unchanged.
- **Reference case used**: `QCP_examples/CAV/verify_20260623_dlc_p028_concatenate/verify_20260623_dlc_p028_concatenate.c` and corresponding `SeparationLogic/examples/CAV/verify_20260623_dlc_p028_concatenate/p028_concatenate_proof_manual.v`.

## Issue 2: Manual proof contained a forbidden lemma
- **Symptom**: The adapted manual proof for `concatenate_entail_wit_14` originally closed a subgoal with `apply derivable1_refl`, which is listed as a forbidden lemma.
- **Fix**: Replaced the `derivable1_refl` step with an explicit `rewrite CharArray.undef_seg_empty; elim_emp; Exists out_l_2; entailer!; eapply problem_28_spec_z_intro; ...` proof. A forbidden-lemma scan of the final `p028_concatenate_proof_manual.v` found no hits.

## Final verification status
- `symexec` reached end of file and regenerated `p028_concatenate_goal.v`, `p028_concatenate_proof_auto.v`, `p028_concatenate_goal_check.v`.
- Dependency-ordered `coqc` sequence passed:
  - `deps/p028_concatenate.v`
  - `p028_concatenate_goal.v`
  - `p028_concatenate_proof_auto.v`
  - `p028_concatenate_proof_manual.v`
  - `p028_concatenate_goal_check.v`
- `run_audit.sh` reported `[audit] SUCCESS`.
- `p028_concatenate_proof_manual.v` contains no `Admitted.` and no forbidden lemmas.
- No `common_case_formal_lib` exists for this case; the staged `deps/p028_concatenate.v` was used read-only.
- Temporary `.aux` files and empty `logs/.tmp` were cleaned.

Final Result: Success
