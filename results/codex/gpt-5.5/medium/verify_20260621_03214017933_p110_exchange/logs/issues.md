# Issues

## Summary

The case completed successfully after one annotation repair and one proof round.

## Issues Encountered

1. Initial annotated C had no loop invariants.
   - Added predicate-first invariants for the two counting loops:
     - first loop: `num == count_even_upto(i, l1)`
     - second loop: `num == count_even_list(l1) + count_even_upto(i, l2)`
   - No spec changes were needed; the staged `deps/p110_exchange.v` definitions were sufficient.

2. VC checking found the generated return witnesses were missing parameter bridge facts.
   - Affected witnesses: `p110_exchange_return_wit_1`, `p110_exchange_return_wit_2`.
   - Cause: the post-loop assertion before return did not carry `lst1 == lst1@pre`, `lst2 == lst2@pre`, `lst1_size == lst1_size@pre`, and `lst2_size == lst2_size@pre`.
   - Fix: added those bridge facts plus size/precondition facts to the final post-loop `Assert`, then reran symexec.

3. Manual proof obligations were generated.
   - Proved all ten manual witnesses in `p110_exchange_proof_manual.v`.
   - No helper lemmas, `Admitted`, or extra `Axiom` were added to the official manual file.

## Tooling Notes

- `qcp-mcp` was not available in this environment, so annotation subagents performed semantic annotation-checking review and the main agent validated with the official `linux-binary/symexec` command.
- The proving subagent used scratch `coqc` fallback and returned a compiling handoff manual.
- Cleanup removed case scratch and Coq compile artifacts. Sandbox-created mount metadata under `logs/.tmp` could not be fully deleted because the filesystem reported `.agents` / `.codex` entries as busy.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- Required annotation, VC proving, and final-check docs under `.agents/skills/`
- Style references: `QCP_examples/QCP_demos_LLM/majorityElement.c`, `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
