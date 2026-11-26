# Issues

## Summary

- No `contract_program_mismatch_blocker` found.
- The program counts even elements across `lst1` and `lst2` and returns `1` iff that count is at least `lst1_size`, matching `problem_110_spec`.
- Added predicate-first loop annotations using existing external predicates from `deps/p110_exchange.v`; no case-local spec lib was needed.

## Encountered Issues

1. `qcp-mcp` was not exposed in this session for the annotation subagent.
   - Resolution: annotation quality gate was performed by static review against QCP rules, then the main agent validated the accepted annotation with formal symexec.

2. Manual VCs required proof work.
   - Witnesses: `p110_exchange_entail_wit_1`, `p110_exchange_entail_wit_2_1`, `p110_exchange_entail_wit_2_2`, `p110_exchange_entail_wit_3`, `p110_exchange_entail_wit_4_1`, `p110_exchange_entail_wit_4_2`, `p110_exchange_entail_wit_5`, `p110_exchange_return_wit_1`, `p110_exchange_return_wit_2`.
   - Resolution: proved all nine witness lemmas in `p110_exchange_proof_manual.v` using local proof facts only; no top-level helper lemmas or new formal lib were introduced.

3. One final-check `goal_check` compile attempt used a mistyped load path.
   - Error: `Invalid character '-' at beginning of identifier "-R"`.
   - Resolution: reran with the exact `-R compcert_lib compcert.lib` load path; `p110_exchange_goal_check.v` compiled successfully.

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
