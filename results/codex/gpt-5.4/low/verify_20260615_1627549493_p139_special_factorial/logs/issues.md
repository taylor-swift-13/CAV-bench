## Issues

- Symexec initially failed at `QCP_examples/CAV/verify_20260615_1627549493_p139_special_factorial/verify_20260615_1627549493_p139_special_factorial.c:30` with `Lack of assertions in some paths for the loop!`.
- Resolution: added a loop invariant before the `for` loop using predicate-first facts:
  - `1 <= i && i <= n + 1`
  - `fact == factorial(i - 1)`
  - `bfact == bfact_coq(i - 1)`
  - conservative numeric bounds for `fact` and `bfact`
- After that change, `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260615_1627549493_p139_special_factorial/verify_20260615_1627549493_p139_special_factorial.c --no-exec-info` reached end of function successfully.

- Current blocker is not a contract/program mismatch. It is an external compile-environment collision during the required official coqc sequence.
- Failing command:
  - `cd SeparationLogic && coqc -Q examples/CAV/verify_20260615_1627549493_p139_special_factorial/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/verify_20260615_1627549493_p139_special_factorial/p139_special_factorial_goal.v`
- Error:
  - `Required library p139_special_factorial matches several files in path`
- Conflicting artifacts found:
  - `SeparationLogic/examples/CAV/verify_20260615_15495019301_p139_special_factorial/deps/p139_special_factorial.vo`
  - `SeparationLogic/examples/CAV/verify_20260615_1627549493_p139_special_factorial/deps/p139_special_factorial.vo`
- Because the user boundary forbids reading/writing unrelated QCP mirror workspaces, I did not modify the older workspace to remove the duplicate bare-import `.vo`.

- Reference examples/docs used:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `tutorial/T3-assertion-and-invariant.md`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260615_1627549493_p139_special_factorial/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_1627549493_p139_special_factorial/logs/agent_last_message_20260615_162754.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
