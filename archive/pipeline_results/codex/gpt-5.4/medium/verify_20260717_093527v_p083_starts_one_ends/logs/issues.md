# Issues

## Resolved

- `symexec` initially failed with `Error: Lack of assertions in some paths for the loop!` at `verify_20260717_093527v_p083_starts_one_ends.c:26:4`.
- Root cause: the `for (int i = 2; i < n; i++)` loop had no `Inv Assert`, so QCP could not connect the loop state to the enumerated contract cases.
- Fix: added a loop invariant that preserves `n == n@pre`, the active range `2 <= n@pre <= 10`, `2 <= i <= n`, and the exact `out` value for each reachable `i` from `2` through `10`.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/group-worker-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-guide.md`
- `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `.agents/skills/annotation-filling/docs/array-string-guide.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `tutorial/T3-6 循环语句的符号执行.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `QCP_examples/QCP_demos_LLM/sum.c`

## Final Status

- `symexec` passed.
- `p083_starts_one_ends_goal.v` compiled.
- `p083_starts_one_ends_proof_auto.v` compiled.
- `p083_starts_one_ends_proof_manual.v` was empty and compiled.
- `p083_starts_one_ends_goal_check.v` compiled.

Final Result: Success
