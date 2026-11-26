## Issues

- `symexec` initially failed with `Lack of assertions in some paths for the loop`, so the loop needed a full invariant.
- Array writes through `data[out->size]` kept failing under concise-only annotation. The fix was to switch the loop invariant and write-site assertions to explicit local-variable/field stores:
  `store(&out, out_inv)`, `store(&data, data_inv)`, `store(&(out_inv->data), data_inv)`, `store(&(out_inv->size), size_inv)`.
- The first generated invariant was too weak for the contract because it only tracked `list_product` and `nondecreasing`. I strengthened it with:
  `(forall k, ... -> prime_Z(factors_done[k]))`,
  `(forall k, ... -> factors_done[k] <= n)`,
  and a no-small-divisor fact encoded as
  `(forall d, 2 <= d && d < i && divides(d, n) => 0 == 1)`.
- `goal_check` then failed because `proof_of_p025_factorize_entail_wit_1` was missing from `VC_Correctness`. I added that proof to `p025_factorize_proof_manual.v`; it initializes the loop invariant from `IntArray::undef_full`.

## References Used

- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/LLM_bench/Algorithms/longest_nondecreasing_subsequence/longest_nondecreasing_subsequence.c`
- `tutorial/T3-assertion-and-invariant.md`
- `QCP_examples/QCP_demos_LLM/sll.c`
- `SeparationLogic/examples/QCP_demos_LLM/undef_uint_array_strategy_proof.v`

## Outcome

- `bash SeparationLogic/examples/CAV/verify_20260611_124524v_p025_factorize/run_audit.sh` returned `0`.

Final Result: Success
