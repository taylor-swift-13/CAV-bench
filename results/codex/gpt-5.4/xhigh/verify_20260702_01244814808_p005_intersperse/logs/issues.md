## Issues

1. Initial formal `symexec` failed at `QCP_examples/CAV/verify_20260702_01244814808_p005_intersperse/verify_20260702_01244814808_p005_intersperse.c:33` with `Assign Exec fail`.
   Root cause: the loop had no invariant preserving the written-prefix shape of `out`, no persistent `IntArray::seg/undef_seg` split, and no arithmetic relation `k == 2 * i - 1`.
   Fix: added one `Inv Assert` around the `for` loop that tracks the processed prefix semantics with `intersperse_list(sublist(0, i, l), delimeter@pre)`, the `out` segment split, and the index arithmetic.

2. After the first successful full-file `symexec`, the generated formal `p005_intersperse_proof_manual.v` stayed empty because a zero-byte file already existed and QCP printed `manual proof file not updated`.
   Fix: preserved the pre-refresh generated files in case-local `.tmp/`, removed only the empty formal manual file, and reran the same official `symexec` command to regenerate the witness skeleton.

3. The first `vc-proving` round stalled in scratch on the local helper inside `proof_of_p005_intersperse_entail_wit_2`.
   Observed error: the induction hypothesis expected a non-emptiness proof before the list element argument, but the scratch script rewrote with `IH x`.
   Fix: reopened the proving round with a re-entry brief. The final proof keeps the helper local to the witness and uses explicit local `assert`s (`Hprefix_len`, `Hintersperse_snoc`, and nested `Hintersperse_snoc_nonempty`) instead of any top-level helper lemma.

## Final State

- Formal `symexec` reaches file end on the active annotated C.
- `deps/p005_intersperse.v`, `p005_intersperse_goal.v`, `p005_intersperse_proof_auto.v`, `p005_intersperse_proof_manual.v`, and `p005_intersperse_goal_check.v` all compile in dependency order.
- `p005_intersperse_proof_manual.v` contains exactly the 3 manual witness proofs:
  - `proof_of_p005_intersperse_entail_wit_1`
  - `proof_of_p005_intersperse_entail_wit_2`
  - `proof_of_p005_intersperse_return_wit_1`
- No `Admitted.` or extra `Axiom` remains in the formal manual.
- No case-local lib update was needed.

## References Used

- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v` for the `seg_to_full` return-proof shape.

## Cleanup

- Removed: case `.tmp/`, case/deps `.aux`, and case-level `.aux` beside the formal target files.
- Residual note: `logs/.tmp` still contains read-only busy `codex-bwrap-synthetic-mount-targets-*` sandbox mount points created by the active execution environment. No proof backup, probe, or Coq scratch artifact remains there from the case workflow itself.

Final Result: Success
