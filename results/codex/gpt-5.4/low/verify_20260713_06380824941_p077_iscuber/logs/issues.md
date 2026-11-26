# Issues

## Runner and parser boundary conflict

- Symptom:
  The required symexec command fails immediately on the staged source file `QCP_examples/CAV/verify_20260713_06380824941_p077_iscuber/verify_20260713_06380824941_p077_iscuber.c`.
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_06380824941_p077_iscuber/p077_iscuber_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_06380824941_p077_iscuber/p077_iscuber_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_06380824941_p077_iscuber/p077_iscuber_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_06380824941_p077_iscuber -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_06380824941_p077_iscuber/verify_20260713_06380824941_p077_iscuber.c --no-exec-info`
- Error:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in ...verify_20260713_06380824941_p077_iscuber.c:1:9`
- Localized cause:
  The staged executable source begins with system-header includes such as `#include <stdbool.h>`. QCP's parser rejects the `<...>` include form here and expects a string literal include.

## Why this blocks compliant repair

- The case-local audit script `SeparationLogic/examples/CAV/verify_20260713_06380824941_p077_iscuber/run_audit.sh` enforces that the executable C tokens remain exactly the original staged program after stripping comments and QCP annotations.
- The same audit script also enforces `expected_contracts = []`, so adding function contracts is not permitted for final acceptance.
- Therefore:
  1. Leaving the staged executable unchanged makes symexec fail before any VC generation.
  2. Rewriting the executable into a QCP-parseable form makes the case fail the source-integrity gate.

## Attempted diagnostic work

- Read repo/QCP skill docs and current case files only.
- Ran the exact required symexec command on the staged source and reproduced the parser failure.
- Inspected the case-local `run_audit.sh` and confirmed the exact executable-token integrity requirement and empty-contract requirement.
- Removed temporary generated `.v` files created during diagnosis so the mirror does not retain stale artifacts from a non-compliant source variant.

## Status

- This is a runner/tooling/input compatibility blocker, not a proved contract-program mismatch.
- The current mirror is restored to the original staged executable source.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06380824941_p077_iscuber/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06380824941_p077_iscuber/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06380824941_p077_iscuber/logs/agent_last_message_20260713_063808.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
