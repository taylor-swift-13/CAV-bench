# Issues

- Annotation was initially missing the loop invariant for the newly allocated output array. Resolved by adding a predicate-first invariant that tracks the written prefix with `IntArray::seg(data, 0, i, l)`, the unwritten suffix with `IntArray::undef_seg(data, i, n@pre)`, and the prefix property `l[k] == n@pre + 2 * k`.
- `qcp-mcp` / `rocq-mcp` tools were not exposed in this runner session. The fixed phase subagents used isolated scratch files and `coqc`/`symexec` feedback instead; the vc-proving round recorded this as serial fallback, not a proof blocker.
- Annotation scratch first tried an invalid local `out@pre` bridge. Resolved in scratch by using current local values and preserving `n@pre == n0`.
- Final symexec emitted `Warning: manual proof file not updated. file open failed or file already exists.` This is expected with an existing manual file; generated goal/proof_auto/goal_check refreshed and all final coqc checks passed.

References read from allowed QCP examples/docs included `QCP_examples/QCP_demos_LLM/array_cases.c` (`memset` invariant pattern), QCP annotation array docs, VC tactic docs, and final-check docs.

Final Result: Success
