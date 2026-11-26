# Issues

## Symexec Missing Loop Invariant

- Gate: initial symexec
- Symptom: `Lack of assertions in some paths for the loop` at the `for` loop in `verify_20260626_1036031682_p068_pluck.c`.
- Resolution: added a predicate-first loop invariant that preserves the input array, tracks the allocated output struct, and states the processed-prefix spec using `problem_68_spec(sublist(0, i, input_l), output_l)`.
- Follow-up failure: first invariant shape was too abstract for consecutive writes to `data[0]` and `data[1]`; symexec failed at `data[1] = i`.
- Final fix: split the output buffer invariant into explicit size-0 and size-2 resource cases, allowing symexec to rebuild the buffer resource across both writes.

## Manual VC Coverage

- Gate: first `goal_check` after successful symexec
- Symptom: `proof_of_p068_pluck_entail_wit_1` missing from `VC_Correctness`; `p068_pluck_proof_manual.v` was empty.
- Resolution: proved the eight missing manual witnesses in `p068_pluck_proof_manual.v`:
  - `p068_pluck_entail_wit_1`
  - `p068_pluck_entail_wit_2_1`
  - `p068_pluck_entail_wit_2_2`
  - `p068_pluck_entail_wit_2_3`
  - `p068_pluck_entail_wit_2_4`
  - `p068_pluck_entail_wit_2_5`
  - `p068_pluck_return_wit_1`
  - `p068_pluck_return_wit_2`
- No contract/program mismatch was found.

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/array_auto.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`

Final Result: Success
