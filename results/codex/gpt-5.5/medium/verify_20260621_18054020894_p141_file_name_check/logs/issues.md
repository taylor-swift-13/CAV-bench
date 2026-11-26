# Issues

## Resolved

1. Initial symexec failed at the counting loop with:
   `Lack of assertions in some paths for the loop`.
   Fixed by adding a predicate-first loop invariant preserving the string resource, prefix digit/dot counts, established alpha/suffix facts, and live local stores.

2. Generated `p141_file_name_check_goal.v` initially failed to compile because `ascii_range` was not in scope.
   Fixed by adding `/*@ Import Coq Require Import string_bridge */` so generated goals import the staged dependency that defines `ascii_range`.

3. `goal_check` then reported missing safety witnesses `141` and `148`.
   Fixed by strengthening the loop invariant with natural counter bounds:
   `0 <= numdigit && numdigit <= i` and `0 <= numdot && numdot <= i`.

4. Remaining missing functional witnesses were `entail_wit_1_1..1_6`, `entail_wit_2_1..2_4`, and `return_wit_1..23`.
   Fixed in `p141_file_name_check_proof_manual.v` with real witness proofs. No helper lemmas or helper lib changes were needed.

5. The exact broad QCP compile initially hit a stale unrelated compiled artifact:
   `verify_20260621_17485116445_p093_encode/deps/string_bridge.vo`.
   Removed that stale `.vo` only; no source files were changed. The exact dependency-ordered QCP compile then passed.

## Final Status

- Official symexec reached the end of `p141_file_name_check`.
- Exact dependency-ordered QCP `coqc` sequence passed through `p141_file_name_check_goal_check.v`.
- `p141_file_name_check_proof_manual.v` has no `Admitted`, no `Axiom`, and only witness lemmas.
- Staged spec deps have no `Admitted` or `Axiom`.
- No current-case Coq `.aux`, `.glob`, `.vo`, `.vos`, or `.vok` files remain after cleanup.
- `logs/.tmp` contains sandbox mount entries (`.agents`, `.codex`, synthetic mount targets) that are busy while the agent tools are active; no case proof scratch remains there.

Final Result: Success
