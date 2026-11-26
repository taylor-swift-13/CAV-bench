# Verification Issues Log — p159_eat

## Case Overview
- **Problem**: p159_eat ("eat carrots")
- **Mode**: proof-only — the QCP C annotation and Coq spec were already staged correctly; only manual VC proofs remained.
- **Workspace**: `SeparationLogic/examples/CAV/verify_20260614_01492011961_p159_eat/`
- **QCP Mirror**: `QCP_examples/CAV/verify_20260614_01492011961_p159_eat/verify_20260614_01492011961_p159_eat.c`

## Issues Encountered

### 1. Unproved manual obligations in `p159_eat_proof_manual.v`
- **Symptom**: After symbolic execution, `p159_eat_proof_manual.v` contained five `Admitted` obligations:
  - `p159_eat_safety_wit_6`
  - `p159_eat_safety_wit_10`
  - `p159_eat_safety_wit_12`
  - `p159_eat_return_wit_1`
  - `p159_eat_return_wit_2`
- **Root Cause**: The auto-solver could not discharge integer-range safety conditions and the array/struct construction obligations for the two return branches.
- **Resolution**: Provided manual Rocq proofs:
  - Safety witnesses: `pre_process`; unfold `problem_159_pre`; `split_pures`; `lia`.
  - Return witnesses: construct the two-element output list explicitly; use `split_pure_spatial`, `cancel` for struct fields, `IntArray.full_unfold` and `IntArray.seg_single` to assemble the two-element `IntArray::full` predicate, then finish pure goals with `lia`/`reflexivity` and the spec with `unfold problem_159_spec`.

### 2. Large number of Coq load-path remapping warnings
- **Symptom**: `coqc` invocations emitted many `[overriding-logical-loadpath,filesystem,default]` warnings.
- **Root Cause**: The project-wide `_CoqProject`/dependency setup binds overlapping logical paths; this is a known artifact of the shared SimpleC/SeparationLogic build.
- **Resolution**: Warnings are benign and do not affect proof checking; final audit still reports `[audit] SUCCESS`.

## Final State
- `run_audit.sh` returned `0`.
- `p159_eat_proof_manual.v` contains no `Admitted`, `admit`, `Abort`, or `Axiom`.
- All generated Coq artifacts (`p159_eat_goal.v`, `p159_eat_proof_auto.v`, `p159_eat_goal_check.v`) compile successfully.
