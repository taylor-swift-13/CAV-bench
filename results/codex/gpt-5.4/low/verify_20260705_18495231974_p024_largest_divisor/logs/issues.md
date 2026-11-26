## contract_program_mismatch_blocker

- Case: `p024_largest_divisor`
- Active C: `QCP_examples/CAV/verify_20260705_18495231974_p024_largest_divisor/verify_20260705_18495231974_p024_largest_divisor.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260705_18495231974_p024_largest_divisor`
- Read-only dep: `SeparationLogic/examples/CAV/verify_20260705_18495231974_p024_largest_divisor/deps/p024_largest_divisor.v`

### Observed failures

1. The staged dep file defines only:
   - `problem_24_pre : nat -> Prop`
   - `problem_24_spec : nat -> nat -> Prop`

2. The active C contract is staged around:
   - `problem_24_pre_z : Z -> Prop`
   - `problem_24_spec_z : Z -> Z -> Prop`

3. After aligning the import to the staged dep module (`Require Import p024_largest_divisor`) and rerunning symexec, `goal.v` compile fails because the dep does not provide the `_z` predicates:

```text
File "./examples/CAV/verify_20260705_18495231974_p024_largest_divisor/p024_largest_divisor_goal.v", line 25, characters 28-44:
Error: The reference problem_24_pre_z was not found in the current environment.
```

4. I then tested the only annotation-level fallback that preserves the staged dep, namely replacing the contract references with `problem_24_pre` / `problem_24_spec`. That moved the failure to a type mismatch at `goal.v` compile:

```text
File "./examples/CAV/verify_20260705_18495231974_p024_largest_divisor/p024_largest_divisor_goal.v", line 25, characters 43-48:
Error:
In environment
n_pre : Z
The term "n_pre" has type "Z" while it is expected to have type "nat".
```

5. I also tested whether the C annotation layer could bridge the mismatch with `Z.to_nat(...)`. QCP rejected that at symexec parse time:

```text
fatal error: Use of undeclared identifier `Z' in QCP_examples/CAV/verify_20260705_18495231974_p024_largest_divisor/verify_20260705_18495231974_p024_largest_divisor.c:17:1
```

### Why this is a blocker

- The executable C program itself is consistent.
- The blocker is that the staged read-only contract artifact and the active C contract interface do not agree on the exported predicate names or argument types.
- The dep is read-only, and the allowed final-check compile sequence only compiles:
  - staged deps
  - `goal.v`
  - `proof_auto.v`
  - `proof_manual.v`
  - `goal_check.v`
- Because `goal.v` already fails before any manual VC proof starts, this cannot be repaired by annotation refinement or `proof_manual.v`.
- Resolving it requires a Contract-side decision: either stage `_z` wrappers in the dep artifact, or restage the C contract/spec pair so both use the same predicate names and the same `Z`/`nat` boundary.

### Related references read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/coq-compilation.md`

Final Result: Fail
