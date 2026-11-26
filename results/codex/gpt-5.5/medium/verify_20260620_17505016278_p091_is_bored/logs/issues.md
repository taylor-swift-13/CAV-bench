# Issues

## Resolved

- Added a predicate-first loop invariant for `p091_is_bored` exposing `bored_sum_prefix`, `bored_isstart_prefix`, and `bored_isi_prefix` while preserving the original function contract and executable code.
- Symexec initially generated a goal using `ascii_range` without importing the defining dependency. Fixed by adding `/*@ Import Coq Require Import string_bridge */` to the annotated C and regenerating the target Coq files through symexec.
- Proved all 10 manual witness obligations in `p091_is_bored_proof_manual.v`.
- Exact Coq compilation was initially blocked by a stale compiled `string_bridge.vo` from another CAV case under the broad `-R examples` load path. Removed only the reported stale compiled artifact; no source file was changed.

## Checks

- Final symexec: passed.
- Dependency-ordered coqc: passed for `string_bridge.v`, `p091_is_bored.v`, goal, proof_auto, proof_manual, and goal_check.
- Manual proof scan: no `Admitted.`, no top-level `Axiom`, no helper lemmas or forbidden top-level definitions.

Final Result: Success
