# Issues

## 2026-06-29 proof-stage run

- Mode: `run-proof`
- Constraint followed: ran symexec exactly once from `QualifiedCProgramming/` and did not rerun it.
- Symexec command:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/p007_filter_by_substring_goal.v --proof-auto-file=SeparationLogic/examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/p007_filter_by_substring_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/p007_filter_by_substring_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.proof_20260629_2017005260_p007_filter_by_substring -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/proof_20260629_2017005260_p007_filter_by_substring.c --no-exec-info
```

- Result: symexec failed before generating usable VC/proof files.
- Key error:

```text
fatal error: Fail to open the file QCP_examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/string.strategies. in QCP_examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/string.h:22:45
```

- Local diagnosis:
  - The staged header [string.h](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/string.h:22) contains `/*@ include strategies "string.strategies" */`.
  - The workspace does not contain `QCP_examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/string.strategies`.
  - A repo copy exists at `QCP_examples/stdlib/string.strategies`, so this is a strategy/include-path workspace setup problem, not evidence of a contract/program semantic mismatch.
- Consequence:
  - `p007_filter_by_substring_goal.v`, `p007_filter_by_substring_proof_auto.v`, `p007_filter_by_substring_proof_manual.v`, and `p007_filter_by_substring_goal_check.v` were left as empty files by the failed symexec run.
  - Proof-stage work could not proceed.
  - Final-check compile sequence could not be run meaningfully because no valid generated files were produced.

- Relevant files inspected:
  - [proof_20260629_2017005260_p007_filter_by_substring.c](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/proof_20260629_2017005260_p007_filter_by_substring.c:1)
  - [string.h](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/string.h:1)
  - [p007_filter_by_substring.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/proof_20260629_2017005260_p007_filter_by_substring/deps/p007_filter_by_substring.v:1)

- Status:
  - Blocked by case workspace setup.
  - Not a confirmed `contract_program_mismatch_blocker`.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/DLC/CAV/output/proof_20260629_2017005260_p007_filter_by_substring/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/proof_20260629_2017005260_p007_filter_by_substring/logs/agent_last_message_20260629_201700.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
