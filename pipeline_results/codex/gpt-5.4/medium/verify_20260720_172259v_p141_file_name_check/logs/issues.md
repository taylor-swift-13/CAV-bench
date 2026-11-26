## Issue Log

- `symexec` initially failed at the `strlen` call because the call site had no `where` witness. Fixed by renaming the spec length binder to `name_len` and adding `/*@ where l = name_chars, n = name_len */`.
- `symexec` then failed on the scan loop with `Lack of assertions in some paths for the loop`. Fixed by adding a loop invariant over the scanned prefix using `count_digits` and `count_byte`.
- The loop invariant initially caused undeclared-Coq-symbol failures for `count_digits` and `count_byte`. Fixed by adding them to the case-local `Extern Coq` block.
- `symexec` then failed with local resource reclaim on `c3` at the post-loop return path. Fixed by retaining the cached local characters `w`, `c0`, `c1`, `c2`, `c3` in the invariant.
- After the first successful `symexec`, `goal.v` failed to compile because the staged dep module was not imported. Fixed by adding `/*@ Import Coq Require Import p141_file_name_check */` to the active annotated C and rerunning `symexec`.
- `goal_check.v` still fails because `proof_auto.v` does not provide the following manual witnesses:
  - `proof_of_p141_file_name_check_safety_wit_141`
  - `proof_of_p141_file_name_check_safety_wit_148`
  - `proof_of_p141_file_name_check_entail_wit_1_1` .. `proof_of_p141_file_name_check_entail_wit_1_6`
  - `proof_of_p141_file_name_check_entail_wit_2_1` .. `proof_of_p141_file_name_check_entail_wit_2_4`
  - `proof_of_p141_file_name_check_return_wit_1` .. `proof_of_p141_file_name_check_return_wit_23`
- While analyzing the missing return witnesses, the original invariant was found too weak: `suffix == 1` and `alpha == 1` alone were insufficient to derive `ValidFileName`. The invariant was strengthened with:
  - `StartsWithLatinLetter(name_chars)`
  - `AllowedExtension(sublist(n - 3, n, name_chars))`
- After regenerating with the stronger invariant, the missing witness set remained the same names, but the witness premises now carry the semantic filename facts needed for the remaining manual proof work.

## Key Failure Snippets

- `Prefill Evaluation failed: Find error in Precondition for function call`
- `Error: Lack of assertions in some paths for the loop!`
- `Use of undeclared identifier 'count_digits'`
- `Fail to Remove Memory Permission of c3`
- `The reference count_digits was not found in the current environment.`
- `The field proof_of_p141_file_name_check_safety_wit_141 is missing in ... VC_Correctness.`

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
- `.agents/skills/annotation-filling/docs/qcp-resource-reclaim-errors.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/swap_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_172259v_p141_file_name_check/logs/leakage_audit.json:categories=cav_parent_scan`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_172259v_p141_file_name_check/logs/agent_last_message_20260720_172854.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
