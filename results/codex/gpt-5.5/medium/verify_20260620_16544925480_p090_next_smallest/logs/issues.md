# Issues

- Initial symexec blocker: the sort call precondition was not derivable. Fixed by adding predicate-first assertions that preserve `input_l`, split `IntArray::full` into `seg + undef_seg`, bind the sorted output, and carry `no_distinct_prefix`.
- VC-checking found annotation bugs from missing `@pre` bridges and missing `lst_size < INT_MAX` / `lst_size > 1` facts. Fixed through scratch-validated annotation rounds and regenerated official goals.
- Proof split changed after the final annotation round: `entail_wit_4` moved to `proof_auto.v`, so the redundant manual lemma was removed to avoid duplicate declarations in `goal_check.v`.
- Manual proof obligations were completed in `p090_next_smallest_proof_manual.v`; no manual `Admitted`, `Axiom`, helper lemma, or forbidden top-level definition remains.
- Cleanup note: case `.tmp` scratch and `.aux` files were removed. `logs/.tmp/.agents`, `logs/.tmp/.codex`, and sandbox mount placeholders under `logs/.tmp/codex-bwrap-synthetic-mount-targets-1000` could not be deleted because they are busy tool mounts.

Final Result: Success
