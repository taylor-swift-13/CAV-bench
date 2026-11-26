# Contract Issues

## Attempt 2 Notes

- Recreated missing `../mid/humaneval/p008_sum_product.c` so the contract-syntax stage can run.
- Added `../mid/humaneval/p008_sum_product.v` with definition-only recursive semantics for the mathematical sum and product used by the function contract.
- RTE/UB audit:
  - `numbers` must denote a readable array of length `numbers_size`.
  - `numbers_size` must satisfy `0 <= numbers_size < INT_MAX` so the loop index update stays in range.
  - Every prefix sum and prefix product must remain within `[INT_MIN, INT_MAX]` to rule out signed-overflow UB in `sum += numbers[i]` and `product *= numbers[i]`.
- Environment issue: the mandatory `.agents/skills/annotation-checking/docs/...` and `.agents/skills/annotation-filling/docs/...` files named in the run instructions are not present in this checkout, so I used the available repo-level contract skill plus `QCP_examples/QCP_demos_LLM` array examples as the closest local guidance.
- Gate check:
  - `coqc ../mid/humaneval/p008_sum_product.v` passed.
  - Local `linux-binary/symexec` accepted the generated C file, loaded the referenced headers/strategies, and reached symbolic execution of `p008_sum_product`; it then failed at the verify-stage loop-invariant requirement (`Lack of assertions in some paths for the loop`), which is consistent with the contract-stage rule that `mid/.c` must not contain `Inv/Assert`.
