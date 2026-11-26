# Issues

- Initial annotation lacked a loop invariant for the accumulator. Added a predicate-first invariant tying `s` to `sum_odd_at_even_upto(i, lv)` while preserving the original contract and C implementation.
- First symexec after annotation failed with `Fail to Remove Memory Permission of i` at the post-loop assertion. The assertion had dropped live local `i`; fixed by retaining `i` bounds, loop-exit fact, and `s == sum_odd_at_even_upto(i, lv)`.
- Symexec then succeeded but the pre-existing zero-byte manual file prevented QCP from generating the manual skeleton. Preserved that stale file under case `.tmp`, regenerated with symexec, then removed temporary artifacts during cleanup.
- `goal_check.v` initially missed five manual witnesses: `p121_solutions_safety_wit_10`, `p121_solutions_entail_wit_1`, `p121_solutions_entail_wit_2`, `p121_solutions_entail_wit_3_1`, and `p121_solutions_entail_wit_3_2`. Added real manual proofs; no helper lemmas or formal lib changes were needed.
- `qcp-mcp` and `rocq-mcp` were not exposed in this tool session. The fixed phase subagents still handled annotation/VC triage/proving boundaries; validation used official `symexec` and dependency-ordered `coqc`.
- Cleanup removed case proof scratch and `.aux` files. `logs/.tmp` contains sandbox-created busy synthetic mount entries that cannot be deleted while this process is active.

Final Result: Success
