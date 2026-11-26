# Issues

- Case: `p138_is_equal_to_sum_even`
- Input C: `QCP_examples/CAV/verify_20260614_13000019834_p138_is_equal_to_sum_even/verify_20260614_13000019834_p138_is_equal_to_sum_even.c`
- Formal dir: `SeparationLogic/examples/CAV/verify_20260614_13000019834_p138_is_equal_to_sum_even`
- Audit script: `SeparationLogic/examples/CAV/verify_20260614_13000019834_p138_is_equal_to_sum_even/run_audit.sh`

## Issue History

- Initial state: `p138_is_equal_to_sum_even_proof_manual.v` contained `Admitted` placeholders for the three return witnesses.
- Main proof issue: the return witnesses are separation-logic entailments, not plain `Prop` proofs. Direct `split` / `constructor` attempts on the unfolded proposition were not enough.
- Secondary proof issue: `problem_138_spec` uses `mod` while the VC preconditions expose parity via `%`; the proof needed an explicit bridge between `Z.modulo` and `Z.rem` via divisibility.
- Final fix:
  - split the entailments with `split_pure_spatial` / `split_pures`
  - used `Intros_p` to extract the pure hypotheses
  - used `Z.mod_divide` and `Z.rem_divide` to connect the two parity notations
  - kept `proof_manual.v` helper-free and removed all `Admitted`

## Verification

- `coqc` passed for:
  - `deps/p138_is_equal_to_sum_even.v`
  - `p138_is_equal_to_sum_even_goal.v`
  - `p138_is_equal_to_sum_even_proof_auto.v`
  - `p138_is_equal_to_sum_even_proof_manual.v`
  - `p138_is_equal_to_sum_even_goal_check.v`
- `run_audit.sh` passed with exit code `0`

Final Result: Success
