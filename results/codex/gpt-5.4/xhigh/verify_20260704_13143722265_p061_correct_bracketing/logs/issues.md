## Issues

- Symexec initially failed with `Lack of assertions in some paths for the loop` at the `for` loop in `verify_20260704_13143722265_p061_correct_bracketing.c`.
- Fixed by adding a loop invariant that tracks:
  - `level = paren_level_upto(i, l)`
  - `paren_nonnegative_prefix(i, l)`
  - unchanged string ownership via `CharArray::full`
  - basic range facts `0 <= i <= n` and `0 <= level <= i`
- After symexec succeeded, `p061_correct_bracketing_proof_manual.v` was empty. I filled the 7 manual witness proofs:
  - `entail_wit_1`
  - `entail_wit_2_1`
  - `entail_wit_2_2`
  - `entail_wit_2_3`
  - `return_wit_1`
  - `return_wit_2`
  - `return_wit_3`
- Proof structure stayed within the file contract: no helper lemmas, no extra axioms, no `Admitted`.

## Reference Cases Read

- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
