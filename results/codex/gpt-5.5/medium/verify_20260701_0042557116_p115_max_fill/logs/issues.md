# Issues

## Annotation

- Initial C file had only the function contract, with no loop invariants.
- Added predicate-first annotations for:
  - outer processed-row total: `out == trips_prefix_z(rows, i, capacity@pre)`
  - inner row prefix sum: `sum == row_sum_prefix_z(Znth(i, rows, nil), j)`
  - 2D row split/merge resources using `IntPtrArray2::missing_i` and `IntArray::full`.
- No staged spec changes were needed. The existing `p115_max_fill.v` definitions were used.

## Proof

- Manual obligations were generated after symexec.
- VC checking classified all obligations as proofable; arithmetic/spec bridge obligations needed local proof work.
- First proving round solved all non-return manual witnesses and blocked on `proof_of_max_fill_return_wit_1`.
- Second proving round completed `proof_of_max_fill_return_wit_1` using local assertions only.
- Source-integrity audit then caught that braces added around `if (sum>0)` changed the normalized executable text, although not semantics. The braces and branch-local assertions were removed to restore the original executable program.
- Symexec was rerun after that no-brace annotation adjustment, invalidating the previous proof skeleton. A third proving round adapted the previous proof pattern to the refreshed witnesses `max_fill_entail_wit_6_1` and `max_fill_entail_wit_6_2`.
- Final formal proof has no top-level helper lemmas, no `Admitted`, no extra `Axiom`, and no forbidden lemma use.

## Cleanup

- Removed case `.tmp` scratch and Coq compile artifacts (`.aux`, `.vo`, `.vok`, `.vos`, `.glob`) from the active case directory.
- `logs/.tmp` could not be deleted because it is a busy sandbox-mounted writable root, not a case artifact created for proof delivery.

## References Read

- `../skills/verify/SKILL.md`
- QCP official skills and requested docs under `.agents/skills/`
- Official style/reference case: `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`
- Official proof reference: `SeparationLogic/examples/QCP_demos_LLM/two_d_int_ptr_array_proof_manual.v`
