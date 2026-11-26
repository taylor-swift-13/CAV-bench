# Issues

## Remaining manual-proof blocker

- scope: `SeparationLogic/examples/CAV/proof_20260623_220005739_p046_fib4/p046_fib4_proof_manual.v`
- status: not final-check clean
- confirmed facts:
  - `symexec` succeeded on `2026-06-23`.
  - Coq compilation succeeded for:
    - `deps/p046_fib4.v`
    - `p046_fib4_goal.v`
    - `p046_fib4_proof_auto.v`
    - `p046_fib4_proof_manual.v`
    - `p046_fib4_goal_check.v`
  - `run_audit.sh` succeeded, including source-integrity checks.
- final-check failure reason:
  - `rg -n '\\bAdmitted\\.|\\bAxiom\\b' .../p046_fib4_proof_manual.v .../deps/p046_fib4.v`
  - remaining `Admitted` sites:
    - `proof_of_p046_fib4_entail_wit_2`
    - `proof_of_p046_fib4_return_wit_2`
    - `proof_of_p046_fib4_return_wit_3`
    - `proof_of_p046_fib4_return_wit_4`
    - `proof_of_p046_fib4_return_wit_5`
- diagnosis:
  - this is not a `contract_program_mismatch_blocker`.
  - the hard unsolved obligation is the loop-step witness `proof_of_p046_fib4_entail_wit_2`, which needs a clean recurrence/fuel-stability proof for `fib4`.
  - the base-return witnesses were left admitted after the recurrence proof attempt was rolled back to restore a compilable mirror state.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260623_220005739_p046_fib4/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260623_220005739_p046_fib4/logs/agent_last_message_20260623_220005.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
