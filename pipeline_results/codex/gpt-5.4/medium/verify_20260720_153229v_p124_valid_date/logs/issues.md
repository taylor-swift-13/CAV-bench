# Issues

## 1. `strlen(date)` precondition derivation failed during first symexec

- Symptom:
  `Cannot derive the precondition of function strlen` and then `Prefill Evaluation failed` at `verify_20260720_153229v_p124_valid_date.c:30`.
- Cause:
  The call site did not explicitly bind the `strlen` spec variables, and the local variable name `n` also conflicted with the function-spec binder name `n`.
- Fix:
  Added `/*@ where l = l, n = n */` to the call and renamed the local length variable from `n` to `len`.

## 2. The date-format loop had no invariant

- Symptom:
  `Error: Lack of assertions in some paths for the loop!` at the `for (i = 0; i < 10; i++)` loop.
- Cause:
  QCP required an explicit loop invariant for the already-checked prefix of the date string.
- Fix:
  Added a predicate-first `Inv Assert` expressing:
  `0 <= i <= 10`, `len == 10`, the unchanged string resource, and prefix facts that positions `2` and `5` are `'-'` while all other checked positions are digits.

## 3. `goal_check.v` exposed one missing manual witness

- Symptom:
  `The field proof_of_p124_valid_date_return_wit_1 is missing` when compiling `p124_valid_date_goal_check.v`.
- Cause:
  `proof_auto.v` did not provide the return witness for the `len != 10 -> return 0` branch.
- Fix:
  Added `proof_of_p124_valid_date_return_wit_1` to `p124_valid_date_proof_manual.v`.
  The proof shows that if `retval = n` and `retval <> 10`, then `l` cannot satisfy `valid_date_string`, because `valid_date_string` only matches lists of exactly length `10`.

## References Read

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
- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `SeparationLogic/examples/QCP_demos_human/simple_arith/gcd_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
