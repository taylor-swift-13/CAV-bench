# Issues

## Missing loop assertions

- Initial symexec failed at the outer loop with `Lack of assertions in some paths for the loop`.
- Fixed by adding predicate-first outer and inner `Inv Assert` annotations that preserve both `CharArray::full` resources and track the mathematical state:
  - `out == count_matches_upto(i, l, sub)`
  - `match_progress(i, j, ok, l, sub)` inside the inner loop
  - string length, ASCII range, nonzero, and bounds facts needed by the staged contract.

## Missing generated import

- The generated goal needed `ascii_range`, which is defined by `string_bridge`.
- Fixed by adding `/*@ Import Coq Require Import string_bridge */` before the existing case spec import in the annotated C file.

## Stale empty manual file

- Symexec initially preserved an empty existing `p018_how_many_times_proof_manual.v`, so `goal_check.v` referenced missing manual witnesses.
- Preserved the stale file under the active Coq `.tmp` area, moved it aside, and reran symexec to regenerate the manual proof skeleton from the current annotations.

## Manual proof obligations

- Proved all 14 manual witnesses in `p018_how_many_times_proof_manual.v`.
- The final manual file contains witness proofs only.
- No `Admitted`, no added top-level `Axiom`, and no top-level helper definitions or lemmas were introduced in the official manual file.

## Ambient exact compile collision

- The active case compiled through `goal_check.v` under a scoped validation that excluded unrelated stale CAV proof directories.
- The exact QCP compile sequence also passed once after manual proof integration.
- A later exact rerun now fails at `deps/p018_how_many_times.v` because the Coq load path sees an unrelated stale bare artifact outside the active case:
  `SeparationLogic/examples/CAV/proof_20260624_11524429944_p065_circular_shift/deps/string_bridge.vo`.
- The active exact command also creates `verify_20260624_10540323212_p018_how_many_times/deps/string_bridge.vo`, and Coq reports both files as candidates for bare library `string_bridge`.
- Removing or renaming the unrelated artifact is outside the active case write boundary, so it was not modified.

## Cleanup

- Removed active-case `.tmp` and active-case Coq build artifacts outside the read-only deps directory.
- `logs/.tmp` still contains session-mounted `.agents` / `.codex` paths and could not be removed while those handles are busy.
