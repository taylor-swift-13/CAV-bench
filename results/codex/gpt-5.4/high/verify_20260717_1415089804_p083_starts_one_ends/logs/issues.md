# Issues

## 1. Initial symexec failure

- Failure: `linux-binary/symexec` stopped on `verify_20260717_1415089804_p083_starts_one_ends.c` with `Error: Lack of assertions in some paths for the loop!`
- Location: `QCP_examples/CAV/verify_20260717_1415089804_p083_starts_one_ends/verify_20260717_1415089804_p083_starts_one_ends.c`
- Fix: added a loop invariant for the `for (i = 2; i < n; i++)` loop, preserving:
  - `n == n@pre`
  - `2 <= n <= 9`
  - `2 <= i <= n`
  - `out == 18 * Zpow(10, i - 2)`
  - `0 <= out <= 180000000`

## 2. Missing manual witness proofs

- Failure: `coqc ... p083_starts_one_ends_goal_check.v` failed because `proof_of_starts_one_ends_entail_wit_2` was missing from `p083_starts_one_ends_proof_manual.v`.
- Root cause: after symexec, `p083_starts_one_ends_proof_manual.v` was empty, so the manual entailment/return witnesses were not implemented.
- Fix: filled `SeparationLogic/examples/CAV/verify_20260717_1415089804_p083_starts_one_ends/p083_starts_one_ends_proof_manual.v` with:
  - `proof_of_starts_one_ends_entail_wit_2`
  - `proof_of_starts_one_ends_return_wit_1`
  - `proof_of_starts_one_ends_return_wit_2`

## 3. Proof-shape cleanup

- Constraint: `proof_manual.v` cannot keep helper declarations or forbidden top-level items.
- Fix: inlined the temporary `Z.to_nat`/`Nat.pow` bridge as a local assertion inside the return witness proof, leaving only the three required witness lemmas at top level.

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
- `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `tutorial/T3-6 循环语句的符号执行.md`

Final Result: Success
