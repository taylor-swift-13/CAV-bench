# Issues

## contract_program_mismatch_blocker

- Symptom: `linux-binary/symexec` never reaches VC generation for `p057_monotonic`; it stops at the first loop read from `l[i]`.
- Active C file: `QCP_examples/CAV/verify_20260716_191538v_p057_monotonic/verify_20260716_191538v_p057_monotonic.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260716_191538v_p057_monotonic`
- Primary command:
  ```bash
  linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260716_191538v_p057_monotonic/p057_monotonic_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260716_191538v_p057_monotonic/p057_monotonic_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260716_191538v_p057_monotonic/p057_monotonic_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260716_191538v_p057_monotonic -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260716_191538v_p057_monotonic/verify_20260716_191538v_p057_monotonic.c --no-exec-info
  ```
- Repeated failure:
  ```text
  fatal error: Cannot derive the precondition of Memory Read.
  ```
- Failing site after multiple annotation attempts: the first executable read `l[i]` in the loop body.

## Why this is a blocker

- The executable C cannot be changed; `run_audit.sh` enforces byte-for-byte equivalence after stripping annotations/comments.
- I tried only annotation-side repairs:
  - loop invariant with explicit `FloatArray::full(l, l_size, xs)`
  - explicit bounds for `i` and `i - 1`
  - body-entry and mid-body `Assert` blocks re-exposing the array resource
  - both current-variable and `@pre`-anchored resource shapes
- None of those repairs let `symexec` consume `FloatArray::full` for the first array read.
- Within the allowed read scope, I found no official stdlib/tutorial/example support file showing a working `FloatArray::full` read workflow; the only in-scope float-array declaration is the staged local extern header `QCP_examples/CAV/verify_20260716_191538v_p057_monotonic/float_array_def.h`.

## Contract/program conflict

- The contract requires verification to proceed from:
  ```text
  FloatArray::full(l, l_size, xs)
  ```
  while the original program semantics immediately require reading `l[i]` and `l[i - 1]`.
- Under the current official workflow and in-scope support files, that contract resource is not consumable enough to justify the program's first memory read.
- Because the executable C is fixed and the contract itself is the only logical source for the float-array memory resource, this case must return to Contract/user decision for a supportable float-array specification/library setup.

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
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/bubble_sort.c`
- `SeparationLogic/examples/QCP_demos_LLM/bubble_sort_lib.v`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/LLM_bench/Algorithms/longest_increasing_subsequence/longest_increasing_subsequence.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/CAV/verify_20260716_191538v_p057_monotonic/run_audit.sh`

Final Result: Fail
