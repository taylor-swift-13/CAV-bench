# Issues

- Interactive phase tooling was partially unavailable in this session: there was no exposed `qcp-mcp` or `rocq-mcp`, and the user boundary also forbade repo-level `scripts/` access. I kept the official phase ownership model anyway: `annotation-subagent` produced a scratch-only annotation candidate plus static `annotation-checking`, `vc-checking-subagent` triaged the generated witnesses, and `vc-proving-subagent` used serial scratch-manual `coqc` fallback.
- The initial staged case had no loop invariant or manual proofs. I added a predicate-first loop invariant for the half-prefix mismatch count, one mismatch-branch assert for overflow/range, one loop-body post-assert for the step recurrence, and one exit assert for `i == arr_size / 2`.
- Symexec then generated 6 manual witnesses:
  - `p073_smallest_change_entail_wit_1`
  - `p073_smallest_change_entail_wit_2`
  - `p073_smallest_change_entail_wit_3_1`
  - `p073_smallest_change_entail_wit_3_2`
  - `p073_smallest_change_entail_wit_5`
  - `p073_smallest_change_return_wit_1`
- All 6 witnesses were proved directly in `p073_smallest_change_proof_manual.v` without helper migration or case-local library edits.
- Reference cases actually read for this run:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`
  - `QCP_examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray_proof_manual.v`
  - `SeparationLogic/examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum_proof_manual.v`
- Cleanup note: case-local scratch under the active Coq directory was deleted, as were the generated `.aux` files. The tool sandbox also materialized transient `logs/.tmp` mount-target directories during execution; I removed their file contents but some runtime-owned directory stubs were not removable while the session was still active.

Final Result: Success
