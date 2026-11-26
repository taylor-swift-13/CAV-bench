## Issues

- Symexec round 1 failed at `QCP_examples/CAV/verify_20260702_0051118756_p003_below_zero/verify_20260702_0051118756_p003_below_zero.c:114:4` with `Error: Fail to Remove Memory Permission of num`.
  The final `Assert` before `return 0;` dropped the live local `num` store.
  Fix: re-entered `annotation`, added `num == sum(sublist(0, i, l))` to the final `Assert`, and reran symexec.

- After the first successful symexec, `p003_below_zero_proof_manual.v` stayed empty because symexec preserves an existing manual file and printed `Warning: manual proof file not updated. file open failed or file already exists.`.
  Fix: backed up the current target `.v` files into the case-local `.tmp/`, removed the stale empty formal manual, reran symexec, and regenerated the latest manual skeleton.

- `goal_check.v` then reported `The field proof_of_p003_below_zero_entail_wit_1 is missing`.
  Root cause: five manual entailment witnesses required real proofs.
  Fix: triaged all five as proofable with no helper lemmas and proved:
  `p003_below_zero_entail_wit_1`,
  `p003_below_zero_entail_wit_2`,
  `p003_below_zero_entail_wit_3`,
  `p003_below_zero_entail_wit_5`,
  `p003_below_zero_entail_wit_7`.

- Reference material actually used:
  `QCP_examples/QCP_demos_LLM/sum.c`
  `QCP_examples/QCP_demos_LLM/majorityElement.c`
  `.agents/skills/annotation-filling/docs/incorrect-examples/max_sub_array.c`
  `.agents/skills/annotation-filling/docs/qcp-resource-reclaim-errors.md`

- Cleanup status:
  case-local proving/annotation `.tmp` was removed;
  case-local `.aux` files were removed;
  `logs/.tmp` still contains environment-managed `codex-bwrap-synthetic-mount-targets-*` mount directories that immediately regenerate during deletion attempts, so they were left as non-case residuals.

Final Result: Success
