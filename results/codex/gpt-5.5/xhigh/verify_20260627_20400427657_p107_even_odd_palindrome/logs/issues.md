# Issues

## Symexec Annotation Gaps

- Initial symexec failed at `verify_20260627_20400427657_p107_even_odd_palindrome.c:62:4` with `Lack of assertions in some paths for the loop`.
- Added complete loop invariants for `is_pal` and the main counting loop using existing spec predicates `pal_reverse_loop_state` and `pal_count_prefix`.
- A second symexec run then failed at `data[0] = num2` with `Assign Exec fail`.
- Fixed the output-buffer annotations by using the struct field resource as the binding, preserving count bounds, and reshaping the fresh output buffer with `IntArray::undef_seg(data, 0, 2)`.

## Manual VC Gap

- After symexec succeeded, `goal_check.v` initially failed because the empty `proof_manual.v` lacked `proof_of_is_pal_safety_wit_3`.
- `vc-checking` classified the missing manual witnesses as proofable; `vc-proving` produced 15 helper-free witness lemma proofs.
- Integrated the verified scratch manual into `p107_even_odd_palindrome_proof_manual.v`.

## Final Resolution

- Final symexec succeeded.
- Dependency-ordered `coqc` succeeded for the staged spec dependency, generated goal, proof auto, proof manual, and goal check.
- Review found no `Admitted.` or `Axiom` in `p107_even_odd_palindrome_proof_manual.v` or the staged spec dependency.
