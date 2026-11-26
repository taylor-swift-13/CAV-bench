## Issues

- Symexec initially failed at the `strlen(s)` call because QCP did not instantiate the callee precondition automatically. This was fixed by adding an explicit `where` clause at the call site.
- Symexec then failed on missing loop assertions and later on local resource reclaim for `has_letter`. This was fixed by adding loop invariants for the scan / flip / reverse loops and by preserving live locals in branch-exit assertions.
- VC triage showed an annotation bug in the branch-local invariants: the flip branch did not retain `contains_letter(l) == 1`, and the reverse branch did not retain `contains_letter(l) != 1`. Those facts were added to the two branch invariants and their exit assertions so the final `problem_161_spec` branch can be selected semantically.
- Current official audit blocker is environmental, not semantic:
  - `bash SeparationLogic/examples/CAV/verify_20260616_1753158760_p161_solve/run_audit.sh`
  - fails at the first compile step for `examples/CAV/verify_20260616_1753158760_p161_solve/deps/string_bridge.v`
  - error excerpt:
    - `Warning: Cannot open examples/CAV/verify_20260616_1753158760_p161_solve/deps`
    - `Error: Can't find file ./examples/CAV/verify_20260616_1753158760_p161_solve/deps/string_bridge.v`
- The active case directory currently has no `deps/` subdirectory, so the required dependency-ordered compile chain cannot start. Per prompt boundary, I did not recreate staged bare spec deps myself.

## References Used

- `QCP_examples/QCP_demos_LLM/chars.c`
- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strcpy_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_1753158760_p161_solve/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_1753158760_p161_solve/logs/agent_last_message_20260616_175315.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
