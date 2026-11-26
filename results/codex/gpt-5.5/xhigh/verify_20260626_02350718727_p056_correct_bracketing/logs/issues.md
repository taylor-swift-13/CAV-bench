# Issues

## Resolved Annotation Issues

- Initial symexec failed at the `for` loop due to a missing loop assertion.
  - Fix: added a predicate-first invariant tracking `level == angle_level_upto(i, l)`, `angle_nonnegative_prefix(i, l)`, bounds, input facts, and `CharArray::full`.
- VC checking found `entail_wit_4` invalid because the post-update assertion dropped `angle_nonnegative_prefix(i, l)`.
  - Fix: carried `angle_nonnegative_prefix(i, l)` through the post-update assertion.
- VC proving found generated post-update and early-return VCs requiring local stores not present in their preconditions.
  - Fix: removed impossible `store(&level)`, `store(&n)`, and `store(&i)` conjuncts from the immediate post-update assertion and immediate negative-return assertion.
- VC proving found post-loop assertions requiring impossible `level` / `n` local stores.
  - Fix: removed `store(&level)` and `store(&n)` from the three post-loop assertions while retaining `store(&i)` for QCP local cleanup.

## Resolved Proof Issues

- Manual proof obligations were discharged in `p056_correct_bracketing_proof_manual.v`.
- The final manual file contains only witness proof lemmas for `safety_wit_4` and `entail_wit_1..7`.
- Return witnesses are provided by generated `proof_auto`; duplicate return lemmas were intentionally not added to `proof_manual`.

## Local Environment Note

- The prompt's exact `coqc` command for `deps/p056_correct_bracketing.v` encountered a duplicate bare `string_bridge.vo` from an unrelated CAV workspace outside this active case.
- I did not modify unrelated workspaces. To validate the active case, I ran the same dependency order in an active-case-only `.tmp/final_iso` overlay containing only this case and required `QCP_demos_LLM` char-array strategy files; that isolated check compiled through `goal_check`.
