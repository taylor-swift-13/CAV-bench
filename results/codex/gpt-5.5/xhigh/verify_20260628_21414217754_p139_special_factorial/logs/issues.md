# Issues

- Annotation gap: the staged C initially had only the function contract, so symexec generated loop/update/return manual VCs.
  - Resolution: added a predicate-first loop invariant for `fact == factorial(i - 1)` and `bfact == bfact_coq(i - 1)`, with bounded arithmetic facts for `1 <= n <= 8`.
  - Spec lib update: none. The staged bare spec already defines `problem_139_spec n r := r = bfact_coq n`.

- Manual proof obligations: symexec generated seven admitted manual VCs in `p139_special_factorial_proof_manual.v`.
  - Resolution: proved all seven witness lemmas using `pre_process`, separation-logic splitting where needed, bounded case analysis for `i in 1..8`, and arithmetic.
  - No helper lemmas, new imports, new Axioms, or top-level definitions were added to the final manual proof file.

- Cleanup caveat: case `.tmp` and `.aux` artifacts were removed. The sandbox recreates busy mount directories under `logs/.tmp`; their files were deleted where possible, but two mount-backed directories reported `Device or resource busy`.

Final Result: Success
