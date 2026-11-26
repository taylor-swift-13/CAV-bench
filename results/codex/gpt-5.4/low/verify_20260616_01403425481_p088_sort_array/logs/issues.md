## Current Issues

- `symexec` now succeeds to end of `p088_sort_array`.
- Generated `goal.v` / `proof_auto.v` compile after fixing the Coq import annotation in the C file to use `SimpleC.EE.CAV.verify_20260616_01403425481_p088_sort_array.deps.p088_sort_array`.
- `goal_check.v` still fails because `proof_manual.v` is incomplete.

## Active Blocker

- The first manual witness `p088_sort_array_entail_wit_1` still exposes an extra local store:
  `&( "t") # Int |-> 0 ** (...) |-- (...)`
- Even after changing the first loop invariant to use an existential logical variable `tv` and `data_at(&t, tv)`, the generated witness still drops the local `t` store on the RHS and only retains the pure fact `0 = 0`.
- This means the remaining issue is not array mathematics but how this QCP case expects the loop-entry entailment to discharge or preserve the local `t` store.

## Relevant Evidence

- Probe on `.tmp/entail1_probe.v` shows the residual spatial goal after `cancel`:
  `&( "t") # Int |-> 0 ** (...) |-- (...)`
- `Search (?P ** ?Q |-- ?P)` in Coq only surfaced:
  `derivable1_sepcon_emp_l`
  `sepcon_cancel_lhs_emp`
  and did not expose an obvious theorem that directly drops a `store`.

## Files Touched

- `QCP_examples/CAV/verify_20260616_01403425481_p088_sort_array/verify_20260616_01403425481_p088_sort_array.c`
- `SeparationLogic/examples/CAV/verify_20260616_01403425481_p088_sort_array/p088_sort_array_proof_manual.v`

## Reference Material Used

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
- `.agents/skills/final-check/docs/coq-compilation.md`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_01403425481_p088_sort_array/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_01403425481_p088_sort_array/logs/agent_last_message_20260616_014035.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
