# Issues

## 2026-06-25 proof-stage blocker

- Scope: `SeparationLogic/examples/CAV/proof_20260625_00380219051_p103_rounded_avg/p103_rounded_avg_proof_manual.v`
- Symptom: after the required one-shot `symexec`, the generated manual obligations included nontrivial arithmetic/base-conversion VCs around `binary_count_state`, `binary_fill_full_state`, and the final `problem_103_spec` string witness.
- What was tried:
  - Read the requested repo/QCP skills and docs before editing.
  - Ran `symexec` exactly once from `QualifiedCProgramming`.
  - Inspected the generated `goal.v` / `proof_manual.v`.
  - Attempted direct manual proofs for the simpler pure/`CharArray` obligations.
  - Attempted to reuse the generated `p103_rounded_avg_proof_auto.v` as a library reference; this was not usable as a normal proof source in the manual file.
- Blocking detail:
  - The remaining obligations need real lemmas/proofs about:
    - `Zlength (binary_digits n)` growth/monotonicity bounds
    - transition of `binary_count_state` across `t / 2`
    - transition of `binary_fill_full_state` after writing one binary digit
    - `string_of_list (binary_digits n) = to_binary n`
  - Those facts are not already available in the staged deps as directly consumable lemmas.
- Current state:
  - The staged C file was not edited.
  - `proof_manual.v` was restored to the post-symexec baseline so the case is not left in a worse state.
  - Final-check was not run to completion because the manual obligations remain unproved.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_00380219051_p103_rounded_avg/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_00380219051_p103_rounded_avg/logs/agent_last_message_20260625_003802.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
