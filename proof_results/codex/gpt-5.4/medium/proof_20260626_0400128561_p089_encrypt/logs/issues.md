## Issues

- gate: goal-compilation
- status: blocked
- blocker_type: contract_program_mismatch_blocker
- command: `cd SeparationLogic && coqc -Q examples/CAV/proof_20260626_0400128561_p089_encrypt/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260626_0400128561_p089_encrypt/p089_encrypt_goal.v`
- error:
  `File "./examples/CAV/proof_20260626_0400128561_p089_encrypt/p089_encrypt_goal.v", line 37, characters 13-18:
  Error: Expects a single character or a three-digit ASCII code.`
- affected_paths:
  - `SeparationLogic/examples/CAV/proof_20260626_0400128561_p089_encrypt/p089_encrypt_goal.v:37`
  - `SeparationLogic/examples/CAV/proof_20260626_0400128561_p089_encrypt/deps/p089_encrypt.v:17`
  - `SeparationLogic/examples/CAV/proof_20260626_0400128561_p089_encrypt/deps/p089_encrypt.v:25`
- analysis:
  The staged spec dependency opens `char_scope` globally. After `symexec`, the generated goal contains identifiers such as `"out"`, `"n"`, `"i"`, and `"s"` in separation-logic lvalues. During `coqc`, those literals are parsed under the exported character scope and the generated goal stops parsing before any manual witness proof can run.
- why_unfixable_in_run_proof:
  The runner restricts edits to `p089_encrypt_proof_manual.v` and `logs/issues.md` / `logs/metrics.md` after `symexec`. The required fix is outside the proof-only write set because it would require changing the staged dependency in `deps/p089_encrypt.v` or the generated goal.
- contract_vs_program:
  This is an upstream staged contract/spec artifact problem rather than a witness-proof gap. The C program and its annotations were not changed; proof work cannot start because the generated Coq goal does not compile against the supplied dependency.
- commands_run:
  - `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/proof_20260626_0400128561_p089_encrypt/p089_encrypt_goal.v --proof-auto-file=SeparationLogic/examples/CAV/proof_20260626_0400128561_p089_encrypt/p089_encrypt_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/proof_20260626_0400128561_p089_encrypt/p089_encrypt_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.proof_20260626_0400128561_p089_encrypt -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/proof_20260626_0400128561_p089_encrypt/proof_20260626_0400128561_p089_encrypt.c --no-exec-info`
  - `cd SeparationLogic && coqc -Q examples/CAV/proof_20260626_0400128561_p089_encrypt/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260626_0400128561_p089_encrypt/deps/string_bridge.v`
  - `cd SeparationLogic && coqc -Q examples/CAV/proof_20260626_0400128561_p089_encrypt/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260626_0400128561_p089_encrypt/deps/p089_encrypt.v`
  - `cd SeparationLogic && coqc -Q examples/CAV/proof_20260626_0400128561_p089_encrypt/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260626_0400128561_p089_encrypt/p089_encrypt_goal.v`

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260626_0400128561_p089_encrypt/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260626_0400128561_p089_encrypt/logs/agent_last_message_20260626_040012.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
