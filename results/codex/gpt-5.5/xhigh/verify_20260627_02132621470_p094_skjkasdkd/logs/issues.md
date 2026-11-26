# Issues

- `qcp-mcp` was not available to the annotation subagent. The subagent used scratch symexec fallback on the active case annotation; scratch symexec passed and annotation-checking passed with no spec-lib changes.
- The initial official `proof_manual.v` contained 17 generated `Admitted` witness proofs. VC-checking classified all as proofable or needing local helper facts; vc-proving discharged all of them in a scratch manual, then main integrated the proof-only handoff.
- The `vc-proving` worker pipeline was not used because this runner forbids reading `scripts/` and no `rocq-mcp` tool was exposed. The proving subagent used serial scratch `coqc` fallback; this was a tooling fallback, not a proof blocker.
- One final-check `coqc` invocation for `proof_manual.v` had a mistyped load path and failed before checking the case. The exact prompt command was rerun and passed.

No `contract_program_mismatch_blocker` was found. The original executable C statements and the read-only staged contract/spec dependency were preserved.

Reference examples read: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`, `QCP_examples/QCP_demos_LLM/array_cases.c`, and `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`.
