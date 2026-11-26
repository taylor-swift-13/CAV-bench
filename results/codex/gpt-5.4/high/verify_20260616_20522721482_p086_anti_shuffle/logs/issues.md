## Issues

- `symexec` originally failed at `strlen(s)` because the call lacked an explicit `where` witness and the loop had no invariant. Fixed by adding `/*@ where l = l, len = len */` on the `strlen` call and a predicate-first loop invariant in `QCP_examples/CAV/verify_20260616_20522721482_p086_anti_shuffle/verify_20260616_20522721482_p086_anti_shuffle.c`.
- After `symexec` reached file end, the compile chain exposed a bare-spec packaging issue: `goal.v` needed `ascii_range` after `Require Import p086_anti_shuffle`, but the staged spec only imported `string_bridge` without re-exporting it.
- The case-local `deps/` staging under `SeparationLogic/examples/CAV/verify_20260616_20522721482_p086_anti_shuffle` became unstable during repeated audit attempts: the expected staged files `deps/string_bridge.v` and `deps/p086_anti_shuffle.v` were intermittently absent from the active case directory, making the audit chain non-reproducible.
- Once the compile chain advanced past `goal.v`, `goal_check.v` reported the missing manual fields:
  - `proof_of_p086_anti_shuffle_entail_wit_1`
  - `proof_of_p086_anti_shuffle_entail_wit_2_1`
  - `proof_of_p086_anti_shuffle_entail_wit_2_2`
  - `proof_of_p086_anti_shuffle_return_wit_1`
- Relevant references used during this run:
  - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  - `SeparationLogic/examples/QCP_demos_LLM/kmp_rel_proof_manual.v`
  - `QCP_examples/LLM_bench/Engineering/string/memory.c`
  - `SeparationLogic/examples/LLM_bench/Engineering/string/memory_proof_manual.v`
  - `QCP_examples/LLM_bench/Engineering/string/strlen.c`
  - `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`

## Current blocker

- The case is not at a `contract_program_mismatch_blocker`. The remaining blocker is workflow/tooling/state related:
  - active case `deps/` staging is not stable enough to finish the dependency-ordered audit loop, and
  - the manual witness file has not yet been populated for the four remaining VCs.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_20522721482_p086_anti_shuffle/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_20522721482_p086_anti_shuffle/logs/agent_last_message_20260616_205227.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
