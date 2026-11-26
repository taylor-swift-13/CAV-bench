## Current Issues

1. Symexec initially failed at the `strlen(S)` call because the callee spec variables were not instantiated.
   - Symptom: `Cannot derive the precondition of function strlen`
   - Fix: added `/*@ where l = l, n = len */` on the `strlen(S)` call in `verify_20260616_21085628685_p091_is_bored.c`.

2. Symexec then failed at the loop because no loop invariant was present.
   - Symptom: `Error: Lack of assertions in some paths for the loop!`
   - Fix: added a predicate-first `Inv Assert` over the processed prefix, using `bored_sum_prefix`, `bored_isstart_prefix`, and `bored_isi_prefix`, while preserving the full string resource `CharArray::full(S, len + 1, app(l, cons(0, nil)))`.

3. After those annotation fixes, symexec succeeds and generates:
   - `SeparationLogic/examples/CAV/verify_20260616_21085628685_p091_is_bored/p091_is_bored_goal.v`
   - `SeparationLogic/examples/CAV/verify_20260616_21085628685_p091_is_bored/p091_is_bored_proof_auto.v`
   - `SeparationLogic/examples/CAV/verify_20260616_21085628685_p091_is_bored/p091_is_bored_proof_manual.v`
   - `SeparationLogic/examples/CAV/verify_20260616_21085628685_p091_is_bored/p091_is_bored_goal_check.v`

4. The required audit is now blocked by missing staged bare spec dependencies in the read-only case deps path.
   - Symptom from `run_audit.sh`:
     - `Cannot open examples/CAV/verify_20260616_21085628685_p091_is_bored/deps`
     - `Can't find file ./examples/CAV/verify_20260616_21085628685_p091_is_bored/deps/string_bridge.v`
   - Additional confirmation:
     - The current case directory contains no `deps/` subdirectory.
     - Within the allowed read scope, neither `string_bridge.v` nor `p091_is_bored.v` exists under the current case path.
   - Effect:
     - `coqc` never reaches `goal.v`, `proof_auto.v`, `proof_manual.v`, or `goal_check.v`.
     - This is not a `contract_program_mismatch_blocker`; it is a runner/staging blocker outside the writable boundary because the deps path is designated read-only and must be staged externally.

## Example Paths Read

- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `tutorial/T2-pre-post-condition.md`
- `tutorial/T3-assertion-and-invariant.md`
- `tutorial/T8-function-call.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_21085628685_p091_is_bored/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_21085628685_p091_is_bored/logs/agent_last_message_20260616_210856.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
