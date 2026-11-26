# Issues

## Resolved

- Initial symexec failed at `verify_20260621_08482516037_p122_add_elements.c:35:4` with `Lack of assertions in some paths for the loop`.
  - Resolution: added a predicate-first loop invariant tracking `s == sum_two_digit_upto(i, lv)`, preserving `IntArray::full(arr, arr_size@pre, lv)` and the imported pre/range facts.
  - Scratch annotation check passed via isolated symexec before formal integration.

- `p122_add_elements_goal_check.v` initially failed because `p122_add_elements_proof_manual.v` was empty and missed six manual witnesses.
  - Resolution: proved the six missing witness lemmas in `p122_add_elements_proof_manual.v`.
  - The active `deps/p122_add_elements.v` staged spec was not modified; helper reasoning for the return bridge was kept local inside the return witness proof.

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Final Review

- Official symexec completed successfully.
- Dependency-ordered `coqc` sequence completed successfully.
- `p122_add_elements_proof_manual.v` contains no `Admitted` or `Axiom`.
- `deps/p122_add_elements.v` contains no `Admitted` or `Axiom`.
- `p122_add_elements_proof_manual.v` contains only the six manual witness lemmas.
