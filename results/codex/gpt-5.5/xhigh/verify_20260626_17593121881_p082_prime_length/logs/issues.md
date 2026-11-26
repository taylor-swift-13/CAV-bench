# Issues

## Resolved

- Symexec initially failed at the divisor loop with `Lack of assertions in some paths for the loop`.
  - Fix: added a predicate-first `Inv Assert` preserving the string resource, length/nonzero facts, multiplication safety facts, and `prime_prefix(i, n)`.
  - Spec status: reused staged `prime_prefix`, `prime_len`, and `problem_82_spec`; no new spec definition or algorithm mirror was added.

- The first successful symexec did not regenerate `p082_prime_length_proof_manual.v` because an empty manual file already existed.
  - Fix: preserved the empty file under active `.tmp`, reran symexec, and generated the current manual witness skeleton.

- `goal_check` then failed because six manual witness proofs were missing.
  - Fix: proved `safety_wit_4`, `entail_wit_1`, `entail_wit_2`, and `return_wit_1` through `return_wit_3` in `p082_prime_length_proof_manual.v`.
  - No helper lemmas, new top-level definitions, `Axiom`, or `Admitted` remain in the manual file.

## Notes

- `proof_auto.v` still contains QCP-generated `Admitted` lemmas; those are generated artifacts and were not edited.
- No `common_case_formal_lib` is present for this case; the staged bare spec dependency under `deps/` was kept read-only.
