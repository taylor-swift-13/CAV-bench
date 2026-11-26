## Issue 1: generated Coq imports do not match staged deps

- Stage: post-symexec compile gate, before any manual VC proof could begin.
- Symptom:
  - `symexec` succeeded and generated `p039_prime_fib_goal.v`, `p039_prime_fib_proof_auto.v`, `p039_prime_fib_proof_manual.v`, and `p039_prime_fib_goal_check.v`.
  - The first required `coqc` pass on `p039_prime_fib_goal.v` failed with:
    - `Cannot find a physical path bound to logical path coins_39.`
  - After validating a scratch alias for `coins_39`, the next failure was:
    - `The reference problem_39_pre_z was not found in the current environment.`
- Root cause:
  - The staged annotated C imports `coins_39` and declares external Coq symbols:
    - `problem_39_pre_z : Z -> Prop`
    - `prime_fib_spec : Z -> Z -> Prop`
    - `pf_state : Z -> Z -> Z -> Prop`
  - The staged deps mirror only provides [p039_prime_fib.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/proof_20260706_19113713833_p039_prime_fib/deps/p039_prime_fib.v), which defines:
    - `problem_39_pre : nat -> Prop`
    - `problem_39_spec : nat -> nat -> Prop`
    - no `pf_state`
    - no module/file named `coins_39`
- Why this is a blocker for proof-only mode:
  - The generated goal/manual files depend on `coins_39` and those missing symbols before any witness proof can even typecheck.
  - The requested write boundary forbids repairing the staged C contract/imports or the staged deps source.
  - Editing only `p039_prime_fib_proof_manual.v` cannot resolve a missing imported module / missing external spec symbols in `p039_prime_fib_goal.v`.
- Commands run:
  - required one-shot `symexec` from repo root: succeeded.
  - required `coqc` command for `deps/p039_prime_fib.v`: succeeded.
  - required `coqc` command for `p039_prime_fib_goal.v`: failed on `coins_39`.
  - scratch alias validation (read-only investigation): showed the next missing symbols were `problem_39_pre_z`, `prime_fib_spec`, and `pf_state`.
- Conclusion:
  - `contract_program_mismatch_blocker`
  - Upstream staged contract/dependency package is inconsistent for this case: the annotated C / generated VC expect a different Coq spec module interface than the staged deps provide.
  - This cannot be repaired within proof-only scope without changing forbidden staged inputs.

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_19113713833_p039_prime_fib/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_19113713833_p039_prime_fib/logs/agent_last_message_20260706_191137.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
