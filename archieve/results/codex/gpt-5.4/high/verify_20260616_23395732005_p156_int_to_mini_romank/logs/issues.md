## Issues

- audit blocker: `bash SeparationLogic/examples/CAV/verify_20260616_23395732005_p156_int_to_mini_romank/run_audit.sh` fails before any case-local Coq proof checking because `SeparationLogic/examples/CAV/verify_20260616_23395732005_p156_int_to_mini_romank/deps/string_bridge.v` does not exist. The audit log shows:
  - `Warning: Cannot open examples/CAV/verify_20260616_23395732005_p156_int_to_mini_romank/deps`
  - `Error: Can't find file ./examples/CAV/verify_20260616_23395732005_p156_int_to_mini_romank/deps/string_bridge.v`
- staging gap: the prompt declares a read-only staged deps directory containing bare spec files, but the active Coq directory currently contains only:
  - `run_audit.sh`
  - generated `p156_int_to_mini_romank_{goal,proof_auto,proof_manual,goal_check}.v`
  - `logs/agent_audit.log`
  There is no `deps/` subtree to compile.
- boundary consequence: the prompt also forbids writing staged bare spec deps. Because of that, this blocker cannot be repaired from inside the allowed write set.
- proof status after symexec:
  - symexec itself succeeds and generates the four target `.v` files.
  - `p156_int_to_mini_romank_proof_manual.v` currently contains 16 `Admitted.` markers at lines 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60, 63, 66, 69.
  - the generated goals depend on `Require Import p156_int_to_mini_romank.`, so without the staged bare spec file the case cannot enter the required dependency-ordered `coqc` chain.
- reference cases/doc paths actually read for this run:
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `SeparationLogic/examples/QCP_demos_LLM/char_array_strategy_proof.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`
  - `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- next required unblock:
  - restore the staged read-only deps directory expected by the runner, at minimum `deps/string_bridge.v` and `deps/p156_int_to_mini_romank.v`;
  - rerun the required audit;
  - only after deps compile can the 16 manual obligations be typechecked and discharged in the required final-check workflow.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260616_23395732005_p156_int_to_mini_romank/coq/generated/p156_int_to_mini_romank_proof_manual.v`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_23395732005_p156_int_to_mini_romank/logs/agent_last_message_20260616_233957.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
