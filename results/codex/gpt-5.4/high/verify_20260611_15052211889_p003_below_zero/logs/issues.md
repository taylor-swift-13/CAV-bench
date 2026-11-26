## Issues

- Initial state had no generated Coq artifacts for the case, so the workflow started from annotation and first `symexec`.
- `annotation-subagent` could not use `qcp-mcp` in this environment. The annotation round therefore used a manual scratch review and passed the `annotation-checking` gate with a predicate-first invariant/assert design.
- First `vc-proving` round populated all five witness proofs in scratch but stopped on a compile-local proof-shape error in `proof_of_p003_below_zero_return_wit_1`: `split_pure_spatial` was applied after the goal had already unfolded away from a `pure && spatial` shape.
- Second `vc-proving` round fixed that witness by proving the chosen `left` branch semantically after `pre_process`, and the scratch manual then compiled cleanly end-to-end.

## Reference Cases Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `.agents/skills/annotation-filling/docs/incorrect-examples/max_sub_array.c`
- `.agents/skills/annotation-filling/docs/incorrect-examples/max_sub_array_lib.v`

## Resolution

- Added loop invariant plus two in-loop assertions to the formal C file without changing the contract or executable C.
- Proved the five manual witnesses directly in `p003_below_zero_proof_manual.v`.
- Final official sequence succeeded: `symexec`, dependency-ordered `coqc` on deps/goal/proof_auto/proof_manual/goal_check, then `run_audit.sh` with exit code `0`.

Final Result: Success
