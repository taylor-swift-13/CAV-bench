# Issues

## 1. Inner-loop invariant could not bind `j`

- Symptom: `symexec` first failed with `cannot find the program variable j ... in assertion` at the inner `for`.
- Cause: QCP did not accept the predeclared `j` in the inner-loop invariant entry state.
- Resolution: changed the inner loop to `for (int j = i + 1; ... )`, which preserved behavior and matched the official nested-loop annotation style used in `sortArray2.c` / `sortArray3.c`.

## 2. Return-branch assert using C-level `l[i]` / `l[j]`

- Symptom: `symexec` then failed with `Cannot infer size of array` on the success-return assert.
- Cause: the manual assert repeated C-level array reads inside annotation.
- Resolution: removed the explicit success/final return asserts and let QCP generate VCs directly from the loop state and branch condition.

## 3. Local-variable reclaim at function exit

- Symptom: `symexec` next failed with `Fail to Remove Memory Permission of i` at the final return.
- Cause: the added final assert dropped the live local-store resource needed for scope cleanup.
- Resolution: removed the final return assert; the outer-loop exit state already carried the needed logical fact `scanned_i(input_l, l_size, l_size)`.

## 4. Missing manual witness proofs

- Symptom: `goal_check.v` first failed on `proof_of_p043_pairs_sum_to_zero_safety_wit_4`, then on the missing `entail_wit_*` / `return_wit_*` fields.
- Cause: generated `proof_auto.v` provided admitted placeholders for some safety/partial witnesses but did not define the missing manual witness theorems required by `VC_Correctness`.
- Resolution: filled [p043_pairs_sum_to_zero_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260703_19154724082_p043_pairs_sum_to_zero/p043_pairs_sum_to_zero_proof_manual.v) with proofs for:
  - `proof_of_p043_pairs_sum_to_zero_safety_wit_4`
  - `proof_of_p043_pairs_sum_to_zero_entail_wit_1`
  - `proof_of_p043_pairs_sum_to_zero_entail_wit_2`
  - `proof_of_p043_pairs_sum_to_zero_entail_wit_3`
  - `proof_of_p043_pairs_sum_to_zero_entail_wit_4`
  - `proof_of_p043_pairs_sum_to_zero_return_wit_1`
  - `proof_of_p043_pairs_sum_to_zero_return_wit_2`

## 5. Official MCP tooling gap

- Symptom: `qcp-mcp` / `rocq-mcp` were not available in this environment.
- Impact: the official scratch-MCP loops described by the QCP phase skills could not be executed literally.
- Resolution: proceeded with the same phase/file boundaries using the runner-provided `symexec` and dependency-ordered `coqc` checks, and used read-only subagent reports for annotation/vc-checking guidance.
