- The exact requested QCP doc paths under `.agents/skills/annotation-filling/docs/` do not exist in this repo. I read the available closest matches in the same directory: `annotation-guide.md`, `array-string-guide.md`, `pure-proposition-predicates.md`, and `qcp-reference-guide.md`.
- The previous retries exposed three concrete parser constraints for this task file:
  - system headers such as `<limits.h>` are rejected in this contract context;
  - postconditions that mention struct-return fields such as `__return.data` or `__return.size` trigger `Cannot take the address of an rvalue`;
  - `Ensure True` is rejected because `True` is not a recognized annotation assertion in this frontend.
- This retry keeps the root verification headers as bare includes, keeps the local `malloc` declaration, and uses `Ensure emp` so the contract remains parseable without struct-return field projections.
- No companion `../mid/humaneval/p022_filter_integers.v` was created. A later pass will still need a QCP-friendly way to express the functional relation between the `PyValue` input array and the returned `IntArray` value.

## RTE / UB Audit

- Kept `0 <= values_size` so the allocation count is nonnegative.
- Kept `values_size <= 536870911` so `values_size * sizeof(int)` stays within 32-bit signed range when `sizeof(int) == 4`.
- Kept `(values_size == 0 || values != 0)` to exclude null dereference when the loop body reads `values[i]`.

## Local Gate Status

- `gcc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p022_filter_integers.c` passed after this edit.
- `check_spec_wellformed` is not installed in this shell (`command -v check_spec_wellformed` returned no path), so the official wellformed gate cannot be rerun locally.
- `qcp` is not installed in this shell (`command -v qcp` returned no path), so direct symexec cannot be rerun locally.

## Remaining Limitation

- The current contract is safety-oriented and not yet a full mathematical effect spec. The blocking issue is the QCP frontend rejection of struct-return field projections in postconditions for this case shape.
