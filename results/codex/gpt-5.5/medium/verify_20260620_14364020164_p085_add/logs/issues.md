# Issues

- Added the missing loop invariant for `p085_add`; the invariant tracks `s == sum_even_at_odd_upto(i, lv)` and preserves the array/resource facts.
- Manual VC obligations required local pure arithmetic/list-step arguments for `sum_even_at_odd_upto` and loop-exit division. These were discharged inside `p085_add_proof_manual.v` without adding top-level helper lemmas.
- `qcp-mcp` / `rocq-mcp` were unavailable to subagents; both phases used permitted `symexec` / `coqc` fallback checks in scratch.
- Final cleanup removed case Coq `.tmp` scratch and generated Coq build artifacts. `logs/.tmp/.agents` and `logs/.tmp/.codex` remained because the runtime reported them as busy mounts.

Final Result: Success
