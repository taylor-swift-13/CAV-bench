# Issues

## contract_program_mismatch_blocker: missing imported Rocq contract module

- Stage: proof/final-check compile gate after the required single symexec.
- Symexec status: passed; generated `p125_split_words_goal.v`, `p125_split_words_proof_auto.v`, `p125_split_words_proof_manual.v`, and `p125_split_words_goal_check.v`.
- Blocking command:
  `cd SeparationLogic && coqc ... examples/CAV/proof_20260706_05333710807_p125_split_words/p125_split_words_goal.v`
- Error:
  `Cannot find a physical path bound to logical path coins_125.`
- Source of import:
  `QCP_examples/CAV/proof_20260706_05333710807_p125_split_words/proof_20260706_05333710807_p125_split_words.c:32`
  contains `/*@ Import Coq Require Import coins_125 */`.
- Generated files affected:
  `p125_split_words_goal.v`, `p125_split_words_proof_auto.v`, and `p125_split_words_proof_manual.v` all require `coins_125`.
- Available staged dep:
  `SeparationLogic/examples/CAV/proof_20260706_05333710807_p125_split_words/deps/p125_split_words.v`.
- Missing dep:
  no `coins_125.v` exists in the active deps directory or in the permitted QCP tree.

This is not repairable in proof-only mode. Fixing it would require changing the staged annotation import or staging a matching `coins_125.v` dependency, both outside the allowed write set for this run. Manual proofs cannot be checked because `p125_split_words_goal.v` fails to load before any witness theorem is available.

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_05333710807_p125_split_words/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_05333710807_p125_split_words/logs/agent_last_message_20260706_053337.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
