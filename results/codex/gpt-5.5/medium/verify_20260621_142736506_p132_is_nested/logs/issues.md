# Issues

## Resolved

- Missing loop invariant: initial symexec failed at the `for` loop with `Lack of assertions in some paths for the loop`. Added a predicate-first `Inv Assert` using `state == subseq_state_prefix(i, l)` plus range, string, and preservation facts.
- Missing local variable permission: scratch symexec showed the post-body assertion dropped block-local `chr`. Kept `chr == Znth(i, l, 0)` in the post-body assertion until block exit.
- Missing Coq import: generated `goal.v` used `ascii_range` but the C annotation imported only `p132_is_nested`. Added `string_bridge` to the annotation import.
- Stale empty manual proof file: symexec initially preserved an existing empty `p132_is_nested_proof_manual.v`, causing `goal_check.v` to miss manual witnesses. Backed it up under case `.tmp`, regenerated it with symexec, and proved all generated manual witnesses.

## Local Environment Note

- The exact runner compile command encountered duplicate bare `string_bridge.vo` artifacts from unrelated CAV workspaces in this local checkout. I did not modify unrelated workspaces. Local final compilation used active-case-only Coq mappings (`-exclude-dir CAV`, plus explicit active case mapping excluding `deps`) to verify the current source and generated files without the stale artifact collision.
- Case-local `.tmp` scratch and Coq byproducts were removed. `logs/.tmp` contains sandbox runtime mount points (`.agents`, `.codex`) that reported `Device or resource busy` when deletion was attempted; no probe or proof artifacts were left there.

No contract/program mismatch was found.
