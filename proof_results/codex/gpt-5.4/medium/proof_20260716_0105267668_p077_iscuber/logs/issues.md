# Issues

## Resolved

1. Generated `p077_iscuber_proof_manual.v` contained `Admitted.` placeholders and diagnostic `Abort.` lemmas.
   - Resolution: removed the diagnostic split-goal lemmas and replaced the five witness proofs with direct proofs in `p077_iscuber_proof_manual.v`.

2. `iscuber_return_wit_1` required an explicit contradiction argument from `a_pre = x^3` to `Zabs a_pre = |x|^3`, then monotonicity of nonnegative cubes against the loop exit fact `i^3 > Zabs a_pre`.
   - Resolution: proved `~ exists x : Z, a_pre = x * x * x` using `Z.abs_mul`, `Z.abs_nonneg`, and explicit monotone multiplication.

3. `iscuber_return_wit_2` required a sign split to turn `Zabs a_pre = i^3` into an actual cube witness for `a_pre`.
   - Resolution: used `x = i` when `0 <= a_pre` and `x = -i` when `a_pre < 0`, with `Z.abs_eq` / `Z.abs_neq`.

## Reference Files Read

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
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `SeparationLogic/examples/Applications_human/fme/fme_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/bst_insert_rec_proof_manual.v`

## Notes

- Symexec was run exactly once after reading the required skills/docs.
- No staged C, contract, generated goal/proof_auto/goal_check, or deps file was edited.
