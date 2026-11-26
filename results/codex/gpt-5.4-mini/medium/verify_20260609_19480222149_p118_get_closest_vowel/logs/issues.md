# Issues

- `linux-binary/symexec` fails consistently at `p118_get_closest_vowel` line 117 on `strlen(word)`.
- The reported error is unchanged across retries: `Cannot derive the precondition of function strlen for spec (null)`.
- I tried non-semantic QCP-side bridges that do not change the audited executable C text:
  - duplicate `strlen` declaration/spec in `verification_stdlib.h`
  - an inline `strlen` helper in `verification_stdlib.h`
  - an explicit `Extern Coq (strlen : list Z -> Z)` declaration
  - a dedicated Coq support module `strlen_support.v`
  - separate and fully qualified Coq import annotations for that module
- None of those changes altered the symexec failure mode.
- Generated artifacts `p118_get_closest_vowel_goal.v`, `p118_get_closest_vowel_proof_auto.v`, and `p118_get_closest_vowel_goal_check.v` remain empty because symexec never completed.
- I do not have evidence of a contract/program semantic mismatch. The blocker is in QCP symbol/spec resolution for the `strlen` call.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_19480222149_p118_get_closest_vowel/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_19480222149_p118_get_closest_vowel/logs/agent_last_message_20260609_194802.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
