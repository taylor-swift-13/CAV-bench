# Issues

## 2026-06-24

- Symexec succeeded on the staged annotated C with the requested one-shot command.
- The repo-level audit/loadpath has a non-case blocker: bare `Require Import string_bridge` collides with another workspace artifact at `SeparationLogic/examples/CAV/verify_20260624_10540323212_p018_how_many_times/deps/string_bridge.vo`, so the stock `coqc` command for this case's `deps/p061_correct_bracketing.v` is ambiguous in the shared workspace.
- To finish proof/final-check without touching other workspaces or `deps/`, I compiled the case in an isolated temporary examples root containing only:
  - this active case
  - `QCP_demos_LLM`
  - the normal shared QCP libraries
- In that isolated root, the final compile chain succeeded in order:
  - `deps/string_bridge.v`
  - `deps/p061_correct_bracketing.v`
  - `p061_correct_bracketing_goal.v`
  - `p061_correct_bracketing_proof_auto.v`
  - `p061_correct_bracketing_proof_manual.v`
  - `p061_correct_bracketing_goal_check.v`
- Manual proof obligations completed in `p061_correct_bracketing_proof_manual.v`:
  - `proof_of_p061_correct_bracketing_entail_wit_1`
  - `proof_of_p061_correct_bracketing_entail_wit_2_1`
  - `proof_of_p061_correct_bracketing_entail_wit_2_2`
  - `proof_of_p061_correct_bracketing_entail_wit_2_3`
  - `proof_of_p061_correct_bracketing_return_wit_1`
  - `proof_of_p061_correct_bracketing_return_wit_2`
  - `proof_of_p061_correct_bracketing_return_wit_3`
- Final hand-written-file review:
  - `p061_correct_bracketing_proof_manual.v`: no `Admitted`, no extra `Axiom`
  - no edits to annotated C, `deps/`, `goal.v`, `proof_auto.v`, or `goal_check.v`
- This is not a `contract_program_mismatch_blocker`; the only environment issue was shared-workspace loadpath ambiguity.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260624_1106415904_p061_correct_bracketing/logs/audit_check_coqc.log`
- Final result detail: `metrics_contains_final_result_success`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260624_1106415904_p061_correct_bracketing/logs/agent_last_message_20260624_110641.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
