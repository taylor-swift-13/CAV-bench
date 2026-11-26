# Issues

- Initial symexec failed at the scan loop with `Lack of assertions in some paths for the loop`.
  - Resolution: added a loop `Inv Assert` tracking `fruit_num1_prefix`, `fruit_num2_prefix`, `fruit_cur_prefix`, preserved string ownership, loop bounds, and digit-update overflow safety.
- After symexec succeeded, `goal_check.v` exposed missing manual witnesses.
  - Resolution: completed helper-free witness proofs in `p067_fruit_distribution_proof_manual.v`.
- The main proof difficulty was bridging `problem_67_pre` to the scanner state used by the loop invariant.
  - Resolution: inlined the scanner-correctness argument inside the return witness proofs; no helper module, `Admitted`, or `Axiom` remains in the manual file.
- `annotation-subagent` could not use `qcp-mcp` because no such tool/session was available in this environment; main validated the accepted annotation via the prescribed `symexec`.

Reference examples/docs used: QCP official skill docs listed in the prompt; QCP_demos_LLM char-array strategy references.

Final Result: Success
