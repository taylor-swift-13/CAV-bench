Issue 1: symexec failed immediately because the `for` loop had no invariant.

- Symptom: `Error: Lack of assertions in some paths for the loop!`
- Location: `QCP_examples/CAV/verify_20260716_00122829379_p151_double_the_difference/verify_20260716_00122829379_p151_double_the_difference.c:26`
- Resolution: added a loop invariant preserving the `IntArray::full` resource, `@pre` bridges, bounds on `i`, and the staged prefix relation `problem_151_prefix_z(input, i, sum)`.

Issue 2: manual VC proof required bridging the generated C remainder fact `x % 2 <> 0` to the staged Coq spec based on `Z.odd`.

- Symptom: `proof_manual.v` initially failed while proving the odd-number branch obligations.
- Resolution: in `p151_double_the_difference_proof_manual.v`, converted C remainder facts to `mod` using `Z.rem_mod_nonneg`, then used `Zmod_even` and `Zodd_even_bool` to discharge the parity cases. Prefix-step and return obligations were proved from the staged definitions `problem_151_prefix_z` and `problem_151_spec_z`.

Official examples and docs consulted:

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `../skills/verify/SKILL.md`
- `QualifiedCProgramming/.agents/skills/verification-orchestrator/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-checking/SKILL.md`
- `QualifiedCProgramming/.agents/skills/vc-checking/SKILL.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/SKILL.md`
- `QualifiedCProgramming/.agents/skills/final-check/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/annotation-guide.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/array-string-guide.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/reference-cases.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/final-check/docs/final-check-guide.md`

Final Result: Success
