# Issues

## Annotation Gap

- Symptom: generated `p098_count_upper_return_wit_1` initially required `CharArray.full s_pre ...` while the loop invariant only preserved `CharArray.full s ...`.
- Location: `QCP_examples/CAV/verify_20260620_21072519819_p098_count_upper/verify_20260620_21072519819_p098_count_upper.c`.
- Fix: added `s == s@pre` to the loop invariant, then reran official symexec.
- Result: refreshed return VC uses `s_pre` consistently and became proofable.

## Manual Proof Obligations

- Symptom: `p098_count_upper_proof_manual.v` contained nine `Admitted` witness lemmas.
- Fix: completed all nine witness proofs. The final manual file contains only witness lemmas and no helper declarations.
- Key proof work: step cases unfold `count_upper_even_upto`; return proof bridges `count_upper_even_upto (Zlength l) l` to `count_upper_even_from 0 l` locally inside the witness proof.

## Coq Load Path Conflict

- Symptom: exact compile of `deps/p098_count_upper.v` failed because bare `Require Import string_bridge` matched both the active case `deps/string_bridge.vo` and a stale compiled artifact from another CAV workspace visible through `-R examples SimpleC.EE`.
- Resolution: quarantined the stale non-source artifact to `/tmp/qcp_stale_coq_artifact_quarantine/.../string_bridge.vo`; no source files were changed.
- Result: the prompt's dependency-ordered Coq sequence compiled successfully.

## Cleanup Note

- Active case `.aux`, `.vo`, `.vos`, `.vok`, `.glob`, and workflow scratch artifacts were removed after final compile.
- `logs/.tmp` is a live sandbox mount created by the execution environment and could not be removed with `rmdir` (`Device or resource busy`); it is not a proof or case artifact.

Final Result: Success
