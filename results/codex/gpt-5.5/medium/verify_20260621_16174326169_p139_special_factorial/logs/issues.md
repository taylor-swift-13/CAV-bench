# Issues

- Annotation gap: initial active C had no loop invariant, and annotation-subagent reported QCP failed at the `for` loop with `Lack of assertions in some paths for the loop`.
  - Resolution: added a predicate-first loop invariant recording `fact == factorial(i - 1)` and `bfact == bfact_coq(i - 1)`, plus a post-`fact=fact*i` assertion for the loop-step state and overflow bounds.
- Manual VCs: symexec generated five admitted manual witnesses: `safety_wit_4`, `entail_wit_1`, `entail_wit_2`, `entail_wit_3`, and `return_wit_1`.
  - Resolution: vc-checking classified all as provable; vc-proving produced helper-free witness proofs using `pre_process`, pure/spatial splitting, arithmetic, and finite computation over `i = 1..8`.
- Cleanup note: case `.tmp` and Coq compile products were removed. `logs/.tmp` contains environment-owned busy mount entries (`.agents`, `.codex`) that could not be removed by the agent.

No contract_program_mismatch_blocker was found.
