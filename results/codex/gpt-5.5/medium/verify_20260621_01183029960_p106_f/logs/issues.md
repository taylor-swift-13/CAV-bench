# Issues

## Symexec

- Initial symexec failed at `verify_20260621_01183029960_p106_f.c:63` with `Lack of assertions in some paths for the loop`.
- Fix: added a checked loop invariant for the `p106_f` construction loop. The invariant tracks `0 <= i <= n@pre`, `s == triangular(i)`, `p == factorial(i)`, `n@pre == n0`, struct fields, and the array split `IntArray::seg(data, 0, i, sublist(0, i, f_seq(n@pre))) * IntArray::undef_seg(data, i, n@pre)`.
- Spec changes: none. The read-only staged spec `deps/p106_f.v` already defines `problem_106_pre`, `problem_106_spec`, `f_seq`, `triangular`, `factorial`, and `f_seq_int_range`.

## Proof

- `p106_f_goal_check.v` initially failed because manual witnesses were missing, starting with `proof_of_p106_f_safety_wit_4`.
- Fix: added real manual proofs for:
  - `proof_of_p106_f_safety_wit_4`
  - `proof_of_p106_f_safety_wit_7`
  - `proof_of_p106_f_entail_wit_1`
  - `proof_of_p106_f_entail_wit_2_1`
  - `proof_of_p106_f_entail_wit_2_2`
  - `proof_of_p106_f_return_wit_1`
- No contract/program mismatch was found.

## References Used

- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

Final Result: Success
