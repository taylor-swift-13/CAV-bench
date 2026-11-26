# Issues

- `qcp-mcp` was not exposed in this environment. `annotation-subagent` used direct `linux-binary/symexec` on scratch as fallback; formal symexec later succeeded on the active C file.
- Initial early-return assertions included `data_at` resources for `k`, `key`, and `i`, which produced unprovable generated entailments requiring stack heaplets from `emp`. Fixed by keeping only the resources needed for return cleanup (`islower`, `isupper`) and regenerating VCs.
- After regeneration, stale `.vo` files caused a missing split-goal reference during the first manual compile attempt. Recompiled dependency order from `deps` through `goal`, `proof_auto`, `proof_manual`, and `goal_check`.
- A shell rerun typo used `listLib` instead of `listlib`; rerunning with the exact prompt load path fixed the compile.

Final Result: Success
