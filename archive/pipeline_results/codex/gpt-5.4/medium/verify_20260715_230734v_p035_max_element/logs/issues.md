## contract_program_mismatch_blocker

- Failure gate: symbolic execution entry
- Target: `QCP_examples/CAV/verify_20260715_230734v_p035_max_element/verify_20260715_230734v_p035_max_element.c`
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260715_230734v_p035_max_element/p035_max_element_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260715_230734v_p035_max_element/p035_max_element_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260715_230734v_p035_max_element/p035_max_element_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260715_230734v_p035_max_element -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260715_230734v_p035_max_element/verify_20260715_230734v_p035_max_element.c --no-exec-info`
- Key error:
  `fatal error: Cannot derive the precondition of Memory Read.`
  at the first load `l[0]`.

## What was tried

- Added a loop invariant following the official `array_max` pattern from `QCP_examples/QCP_demos_LLM/array_cases.c`.
- Added an entry assertion restating the original `FloatArray::full` resource.
- Added a stronger internal decomposition assertion exposing the first element as
  `FloatArray::seg(l, 0, 1, cons(x0, nil)) * FloatArray::seg(l, 1, l_size, xs_tail)`.

Symexec still failed at the first memory read in every variant, before any loop reasoning or manual proof work.

## Why this is a contract/program mismatch

The immutable contract states:

- `1 <= l_size`
- `FloatArray::full(l, l_size, xs)`
- result equals some array element
- every `xs[j] <= __return`

But the executable program compares using IEEE float `<`:

```c
if (max < l[i]) {
  max = l[i];
}
```

For arrays containing `NaN`, this contract is not semantically valid:

- If `xs[0]` is `NaN`, then `max` is initialized to `NaN`.
- IEEE comparisons with `NaN` are false, so `max < l[i]` does not establish a mathematical maximum.
- The postcondition requires `(forall j, xs[j] <= __return)`, which fails for `j = 0` when `xs[0]` is `NaN`.

So the current contract needs a stronger precondition excluding non-finite / unordered float values, or it must switch to a finite-float memory/spec discipline. That is a contract-level change, which is outside verify-stage permission.

## Relevant references read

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
- `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/LLM_bench/Data_structures/priority_queue/priority_queue.c`
- `SeparationLogic/examples/LLM_bench/Data_structures/priority_queue/priority_queue_lib.v`
- `SeparationLogic/SeparationLogic/ArrayLib.v`
- `tutorial/T4-2 在规约或断言中使用新定义的分离逻辑谓词.md`

Final Result: Fail
