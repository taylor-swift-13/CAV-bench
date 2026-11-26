# Issues

## Resolved

- `p008_sum_product` initially had no loop invariant for the array scan. Added a predicate-first invariant tracking `prefix_sum(lv, i)`, `prefix_product(lv, i)`, stable inputs, unchanged input array ownership, and the allocated output buffer.
- `qcp-mcp` / `rocq-mcp` were unavailable to the delegated subagents in this environment. The annotation subagent used scratch symexec fallback; the proving subagent used serial scratch `coqc` fallback. Both completed without editing formal files.
- Manual proof obligations required direct proofs for prefix sum/product step equations, invariant initialization/preservation, and the final output array/spec bridge. These were proved in `p008_sum_product_proof_manual.v`.

## References Used

- QCP official skills/docs requested in the prompt.
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Final Status

No `contract_program_mismatch_blocker` was found.
