# Contract Issues

## Input Repair

- Stage: `contract-generation`
- Fixed missing generated C by creating `../mid/humaneval/p005_intersperse.c`.

## Missing QCP Docs In Checkout

- The required paths under `.agents/skills/annotation-checking/docs/` and `.agents/skills/annotation-filling/docs/` were not present in this checkout.
- Proceeded with the repo-level contract skill, the task input markdown, and targeted reads from `QCP_examples/QCP_demos_LLM/`.

## RTE And UB Audit

- Required `0 <= numbers_size` to avoid negative loop bounds and invalid array sizes.
- Required `numbers_size <= 1073741824` so the written output length `2 * numbers_size - 1` and the `k = k + 1` updates stay within signed 32-bit `int` range.
- Required separated input/output array resources in the precondition, which rules out harmful overlap between `numbers` and `out`.

## Gate Status

- `check_spec_wellformed`: not available on `PATH` in this checkout (`command not found`).
- Local fallback parse/execution attempt:
  `./linux-binary/symexec --input-file ../mid/humaneval/p005_intersperse.c -IQCP_examples/QCP_demos_LLM --strategy-folder-path QCP_examples/QCP_demos_LLM --no-coq-gen --no-exec-info`
- Fallback result:
  annotation syntax was repaired successfully, then `symexec` progressed into function execution and stopped at the loop body with `Assign Exec fail` at `../mid/humaneval/p005_intersperse.c:36`.
- Interpretation:
  this checkout exposes no spec-only/wellformed runner entrypoint, and the available `symexec` path is stricter than the contract-stage gate because it attempts loop execution without verify-stage invariants.
