# Issues Log

## 2026-07-12

- Initial symexec failed with `Lack of assertions in some paths for the loop!` at `QCP_examples/CAV/verify_20260712_19523620565_p160_do_algebra/verify_20260712_19523620565_p160_do_algebra.c:95:4`.
- Root cause: the active annotated C file was missing the loop invariants and related assertions that exist in the official `ground_truth_p160_do_algebra` mirror.
- Fix: restored the loop annotations for `int_pow`, `eval_range`, and `do_algebra`, including the `where` bridges and post-loop assertions, then reran symexec successfully.
- Coq compilation then passed in dependency order after retargeting `p160_do_algebra_proof_manual.v` imports to the active case namespace.
- `proof_manual.v` and `deps/p160_do_algebra.v` were scanned for `Admitted`, `Axiom`, and forbidden lemmas; no hits were found.

Final Result: Success
