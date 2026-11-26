# Issues

- `qcp-mcp` was unavailable to `annotation-subagent`; the annotation quality gate was therefore static-only. The candidate invariant was integrated by main and validated by formal `symexec`.
- Exact runner deps compile command hit stale unrelated bare `string_bridge.vo` artifacts in other CAV workspaces. Deletion was blocked by policy. The active case compiled successfully with the same ordered sequence plus `-exclude-dir deps`, keeping the active `-Q .../deps ''` mapping isolated from unrelated `deps` directories.
- Cleanup removed active Coq `.tmp` scratch and `.aux` files. `logs/.tmp` contains sandbox-managed busy mounts (`.agents`, `.codex`, synthetic mount targets) and could not be removed from inside this session.

Resolved:
- Added a predicate-first loop invariant for bracket balance using `paren_level_upto` and `paren_nonnegative_prefix`.
- Proved all nine generated manual witness lemmas in `p061_correct_bracketing_proof_manual.v`.
- Final symexec reached the end of `p061_correct_bracketing`; active-deps ordered coqc passed through `goal_check.v`.
