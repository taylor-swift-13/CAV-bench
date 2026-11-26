# Issues

## Annotation

- Initial symexec failed after adding loop annotations:
  - Error: `cannot find the program variable i(403) in assertion`
  - Location: second loop invariant at `verify_20260626_13003714951_p070_strange_sort_list.c:183`
  - Cause: the post-`sort_int_array` assertion omitted the local variable relation for `i`, so QCP could not use `i` in the following loop invariant.
  - Fix: added the meaningful preservation fact `i == lst_size` to that assertion.

## Proof

- `goal_check` initially failed because `p070_strange_sort_list_proof_manual.v` was empty after an earlier failed symexec left stale target files.
  - Fix: preserved stale generated files in the active Coq `.tmp/`, regenerated the manual skeleton, and proved all eight `entail_wit_*` obligations.

## References Used

- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`

No `contract_program_mismatch_blocker` was found.
