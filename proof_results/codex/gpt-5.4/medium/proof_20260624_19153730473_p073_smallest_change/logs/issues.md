## Issues

- Symexec succeeded on the staged annotated C on the first and only run; no annotation or contract edits were needed.
- Manual proof obligations generated in `p073_smallest_change_proof_manual.v`: `safety_wit_9`, `entail_wit_1`, `entail_wit_2_1`, `entail_wit_2_2`, `return_wit_1`.
- Proof strategy:
  - reused direct entailment style from `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - reused split/cancel return-proof shape from `SeparationLogic/examples/QCP_demos_LLM/functional_queue_proof_manual.v`
  - for loop-step obligations, unfolded `count_half_mismatches_upto`, reduced `Z.to_nat (i + 1)` to `S (Z.to_nat i)`, and discharged the mismatch/equality branch with `Z.eqb`
  - for the return obligation, proved `i = arr_size_pre / 2` using `Z.div_unique` from the exit condition `i >= arr_size_pre - 1 - i` and invariant fact `2 * i <= arr_size_pre`
- Final-check results:
  - source integrity check for executable C and function contract: passed
  - `deps/p073_smallest_change.v`: compiled
  - `p073_smallest_change_goal.v`: compiled
  - `p073_smallest_change_proof_auto.v`: compiled
  - `p073_smallest_change_proof_manual.v`: compiled
  - `p073_smallest_change_goal_check.v`: compiled
  - manual proof file contains no `Admitted` and no extra `Axiom`
- Cleanup note:
  - case-local `.aux` files were removed
  - `logs/.tmp/` still contains exec-sandbox synthetic mount artifacts (`codex-bwrap-synthetic-mount-targets-*` / `.agents` / `.codex`) that are environment-owned and were not removable via normal cleanup because the mount points were busy; this was not a proof or contract blocker

Final Result: Success
