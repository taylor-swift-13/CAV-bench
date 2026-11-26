# Issues

## Resolved

- Initial symexec failed at the fill loop with `Lack of assertions in some paths for the loop`.
  - Resolution: added a predicate-first loop invariant for the initialized prefix `sublist(0, i, make_pile(n0))`, remaining `IntArray::undef_seg`, struct fields, and required pre/spec facts.
- First generated manual file was empty, so `goal_check.v` reported missing `proof_of_p100_make_a_pile_safety_wit_3`.
  - Resolution: preserved prior generated files under case `.tmp`, regenerated the manual skeleton, and later cleaned `.tmp`.
- `proof_of_p100_make_a_pile_return_wit_1` was initially unprovable because the loop invariant did not preserve `out != 0` and `data != 0`.
  - Resolution: re-entered annotation, added those non-null facts to the invariant, reran symexec, and proved all manual witnesses.

## References Read

- QCP official skills and docs requested in the prompt.
- Relevant QCP demo examples: `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/sum.c`.

## Final Status

- Symexec reached EOF.
- `p100_make_a_pile_goal_check.v` compiled successfully.
- `p100_make_a_pile_proof_manual.v` has no `Admitted`, no extra `Axiom`, and only witness lemmas.
