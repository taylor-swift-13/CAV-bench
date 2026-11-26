# Issues

## contract_program_mismatch_blocker: generated goal imports missing Coq dependency

- Gate: QCP final-check compile sequence, original deps -> goal.
- Symexec status: succeeded exactly once from `QualifiedCProgramming`; it reached the end of `prime_fib` and generated the four target Coq files.
- Failing command:
  `cd SeparationLogic && coqc -Q examples/CAV/proof_20260706_02305010010_p039_prime_fib/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R stdlib SimpleC.StdLib -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260706_02305010010_p039_prime_fib/p039_prime_fib_goal.v`
- Error:
  `Cannot find a physical path bound to logical path coins_39.`
- Relevant files:
  - `QCP_examples/CAV/proof_20260706_02305010010_p039_prime_fib/proof_20260706_02305010010_p039_prime_fib.c`
  - `SeparationLogic/examples/CAV/proof_20260706_02305010010_p039_prime_fib/p039_prime_fib_goal.v`
  - `SeparationLogic/examples/CAV/proof_20260706_02305010010_p039_prime_fib/deps/p039_prime_fib.v`
- Diagnosis:
  The staged C annotation contains `/*@ Import Coq Require Import coins_39 */`, so symexec generated `Require Import coins_39.` in both `p039_prime_fib_goal.v` and generated proof files. The active deps directory only contains `p039_prime_fib.v`; there is no `coins_39.v` or compiled `coins_39.vo` on the provided load path.
- Why this cannot be repaired in run-proof mode:
  The prompt forbids editing the staged C annotation, deps, generated goal/proof_auto/goal_check files, or adding/remapping dependency files. Since `p039_prime_fib_goal.v` fails to compile before `p039_prime_fib_proof_manual.v` is checked, no manual proof edit can produce runner-acceptable final-check success.
- Required upstream fix:
  Align the staged annotation import with the provided dependency module, or provide the expected `coins_39` dependency in the active deps directory before running proof stage again.

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_02305010010_p039_prime_fib/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_02305010010_p039_prime_fib/logs/agent_last_message_20260706_023050.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
