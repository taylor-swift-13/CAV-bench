contract_program_mismatch_blocker

- Failure gate: symbolic execution could not produce target VC for `p157_right_angle_triangle`.
- Active C path: `QCP_examples/CAV/verify_20260713_0710269026_p157_right_angle_triangle/verify_20260713_0710269026_p157_right_angle_triangle.c`
- Active Coq path: `SeparationLogic/examples/CAV/verify_20260713_0710269026_p157_right_angle_triangle`

Observed failures:

1. Original staged source is not directly accepted by QCP parser because it starts with system-header angle includes.
   Key error:
   `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT ... verify_20260713_0710269026_p157_right_angle_triangle.c:1:9`

2. After reducing the source to a QCP-acceptable surface form only for diagnosis, symexec reached `p157_right_angle_triangle` and then aborted on floating-point arithmetic.
   Key error:
   `invalid type in FpTerm_str`

Why this is a contract/program mismatch blocker:

- The case name and target function name indicate the intended contract is a right-angle-triangle predicate over side lengths.
- The original executable program does not implement that intended contract faithfully:
  it calls integer `abs` on floating-point expressions such as `a*a+b*b-c*c`.
  In C, each floating result is converted to `int` before `abs`, so the test
  `abs(expr) < 1e-4` is equivalent to checking the truncated integer absolute value is `0`,
  not checking real-valued closeness within `1e-4`.
- Therefore a mathematically correct right-triangle contract conflicts with the original program semantics.
- QCP also cannot symbolically execute the floating-point expressions in this case (`invalid type in FpTerm_str`), so the conflict cannot be resolved by annotation or Rocq proof while preserving the original executable program.

Reference material read during diagnosis:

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
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/delta.c`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`

Final Result: Fail
