## Issues

1. `strlen` call precondition was not instantiated.
   Symptom: `Cannot derive the precondition of function strlen` at `verify_20260616_180955374_p140_fix_spaces.c:60`.
   Fix: added `/*@ where l = l, n = len */` to the `strlen(text)` call.

2. The loop lacked a full invariant.
   Symptom: `Lack of assertions in some paths for the loop` at `verify_20260616_180955374_p140_fix_spaces.c:66`.
   Fix: added a predicate-first `Inv Assert` tracking:
   - processed prefix output `fix_spaces_prefix(i, l)`
   - pending trailing spaces `fix_spaces_pending(i, l)`
   - output length `Zlength(out_l) == k`
   - array ownership split `CharArray::full(out, k, out_l) * CharArray::undef_seg(out, k, n + 1)`

3. A local `@pre` bridge was invalid.
   Symptom: `cannot find the program variable out in assertion` at `verify_20260616_180955374_p140_fix_spaces.c:84`.
   Fix: removed `out == out@pre` from the loop invariant because `out` is a post-allocation local, not a function-entry variable.

4. `symexec` now reaches EOF, but final audit is blocked by missing staged deps.
   Symptom from `bash SeparationLogic/examples/CAV/verify_20260616_180955374_p140_fix_spaces/run_audit.sh`:
   - `Can't find file ./examples/CAV/verify_20260616_180955374_p140_fix_spaces/deps/string_bridge.v`
   - warning that `examples/CAV/verify_20260616_180955374_p140_fix_spaces/deps` cannot be opened
   Notes:
   - current active Coq directory has generated `p140_fix_spaces_goal.v`, `p140_fix_spaces_proof_auto.v`, `p140_fix_spaces_proof_manual.v`, and `p140_fix_spaces_goal_check.v`
   - current active Coq directory does not contain the required staged `deps/` directory
   - per runner boundary, I did not create staged bare spec deps manually

## References Read

- `tutorial/T8-function-call.md`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_180955374_p140_fix_spaces/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_180955374_p140_fix_spaces/logs/agent_last_message_20260616_180955.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
