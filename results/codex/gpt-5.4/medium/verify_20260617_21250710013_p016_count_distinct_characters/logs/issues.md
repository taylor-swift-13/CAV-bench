## Current status

- Stage: annotation / symexec
- Audit status: nonzero
- Current failing command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260617_21250710013_p016_count_distinct_characters/p016_count_distinct_characters_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260617_21250710013_p016_count_distinct_characters/p016_count_distinct_characters_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260617_21250710013_p016_count_distinct_characters/p016_count_distinct_characters_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260617_21250710013_p016_count_distinct_characters -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260617_21250710013_p016_count_distinct_characters/verify_20260617_21250710013_p016_count_distinct_characters.c --no-exec-info`

## Failure history

- Initial failure: missing loop assertion on outer loop at `verify_20260617_21250710013_p016_count_distinct_characters.c:50`.
- After adding outer / inner loop annotations: missing live local `j` in inner-loop assertion.
- After adding local-resource forms for `j`: current failure is stable at inner loop body memory read `int d = str[j];`.

## Current failing symptom

- Latest audit log reports:
  `Cannot derive the precondition of Memory Read.`
- Latest location:
  `QCP_examples/CAV/verify_20260617_21250710013_p016_count_distinct_characters/verify_20260617_21250710013_p016_count_distinct_characters.c:139:12`
- This is the inner-loop read `str[j]`; generated `.v` files remain empty because symexec does not complete.

## Annotation directions already tried

- Added outer-loop invariant with:
  `count == count_distinct_lower_upto(i, l)`.
- Added normalization assert:
  `c == lower(Znth(i, l, 0))`.
- Added inner-loop invariant / body assert with:
  `lower_seen_state(...)`.
- Tried local-resource encodings for `j`:
  `has_permission(&j)`, `has_int_permission(&j)`, `undef_data_at(&j)`, `data_at(&j, ...)`.
- Tried both concise and basic-style bindings for `str` / `j`.
- Tried direct bounds:
  `0 <= j`, `j < i`, `j < len`, `j < len + 1`.

## Likely next debugging direction

- Rework the inner-loop annotation into a fully basic local-store shape for all live locals in that block, not just `j`.
- Check whether the inner `for (j = 0; j < i; j++)` requires a different assertion shape than the single-loop `memchr/search` string examples.
- If symexec still stops at `str[j]`, try a smaller, store-centric invariant patterned more closely on tutorial `T3/T4` rather than mixed concise/basic assertions.

## References read

- Repo skill:
  `../skills/verify/SKILL.md`
- QCP skills:
  `.agents/skills/verification-orchestrator/SKILL.md`
  `.agents/skills/annotation-filling/SKILL.md`
  `.agents/skills/annotation-checking/SKILL.md`
  `.agents/skills/vc-checking/SKILL.md`
  `.agents/skills/vc-proving/SKILL.md`
  `.agents/skills/final-check/SKILL.md`
- QCP docs:
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/annotation-filling/docs/annotation-rules.md`
  `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/vc-proving/docs/use-notes.md`
  `.agents/skills/final-check/docs/coq-compilation.md`
  `.agents/skills/final-check/docs/symexec-refresh.md`
  `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
  `.agents/skills/final-check/docs/use-notes.md`
- Example references actually inspected:
  `QCP_examples/LLM_bench/Engineering/string/search.c`
  `QCP_examples/LLM_bench/Engineering/string/memchr.c`
  `QCP_examples/QCP_demos_LLM/majorityElement.c`
  `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`
  `QCP_examples/QCP_demos_LLM/sortArray.c`
  `QCP_examples/QCP_demos_LLM/sortArray2.c`
  `QCP_examples/QCP_demos_LLM/sum.c`
  `QCP_examples/QCP_demos_LLM/chars.c`
  `QCP_examples/QCP_demos_LLM/char_array.strategies`
  `tutorial/T3-assertion-and-invariant.md`
  `tutorial/T4-symbolic-execution.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260617_21250710013_p016_count_distinct_characters/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_21250710013_p016_count_distinct_characters/logs/agent_last_message_20260617_212507.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
