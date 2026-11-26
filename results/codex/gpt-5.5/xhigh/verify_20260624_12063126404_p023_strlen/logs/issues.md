# Issues

## Resolved

- Missing loop invariant in `p023_strlen` blocked verification. Added a predicate-first invariant tracking `0 <= i <= n`, preserved `CharArray::full`, existing `problem_23_pre(l)`, and nonzero processed prefix `forall k, 0 <= k && k < i -> Znth(k, l, 0) != 0`.
- Generated manual obligations `p023_strlen_entail_wit_2` and `p023_strlen_return_wit_1` required sentinel-index reasoning over `l ++ [0]`. Proved them directly in `p023_strlen_proof_manual.v` using existing list facts and arithmetic.
- `annotation-subagent` did not have `qcp-mcp` available, so main validated by formal symexec and dependency-ordered `coqc`.
- Final symexec reported `manual proof file not updated` because the manual file already existed; subsequent `proof_manual` and `goal_check` compilation passed, so the retained manual proofs match the refreshed goals.

## Final Checks

- Symexec reached the end of `p023_strlen`.
- `deps/p023_strlen.v`, `p023_strlen_goal.v`, `p023_strlen_proof_auto.v`, `p023_strlen_proof_manual.v`, and `p023_strlen_goal_check.v` compiled in order.
- No `Admitted.` or extra `Axiom` was found in `p023_strlen_proof_manual.v` or `deps/p023_strlen.v`.
- No forbidden top-level `Definition`, `Fixpoint`, `Inductive`, `Notation`, or `Axiom` was found in `p023_strlen_proof_manual.v`.
- Case-owned `.tmp`, `.aux`, `.vo`, `.glob`, `.vos`, and `.vok` artifacts were cleaned. A sandbox-managed `logs/.tmp` mount remained busy and could not be deleted from inside the tool process.

Final Result: Success
