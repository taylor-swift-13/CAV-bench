# Issues

## Manual proof obligations

- Symptom: `p092_any_int_proof_manual.v` was generated with admitted obligations for `any_int_safety_wit_7`, `any_int_safety_wit_8`, `any_int_safety_wit_9`, and `any_int_return_wit_1` through `any_int_return_wit_7`.
- Cause: the C annotation was sufficient for symbolic execution, but the generated manual branch VCs needed real Rocq proofs.
- Resolution: proved the three safety obligations from `problem_92_pre_z` sum bounds, and proved the seven return obligations by unfolding `problem_92_spec_z` / `problem_92_math_z` and discharging the flag and sum branches with integer arithmetic.
- Structure cleanup: removed generated `_split_goal_` diagnostic stubs with `Proof. Abort.` from the manual file; the actual witness lemmas remain and compile.

## Exact broad load-path collision

- Symptom: the prompt's unmodified broad `coqc` command for `p092_any_int_goal.v` failed before checking this case:
  `Required library p092_any_int matches several files in path`.
- Diagnostic: Coq reported a stale compiled artifact outside the active workspace:
  `SeparationLogic/examples/CAV/proof_20260716_20522322799_p092_any_int/deps/p092_any_int.vo`
  conflicting with the active dependency:
  `SeparationLogic/examples/CAV/verify_20260716_23202222961_p092_any_int/deps/p092_any_int.vo`.
- Boundary handling: unrelated source/workspace files were not read or modified. Direct removal of the stale `.vo` was blocked by execution policy, and `coqclean` is not installed.
- Validation workaround: the same broad logical path was checked successfully with `-exclude-dir proof_20260716_20522322799_p092_any_int`; an active-only load path also passed `goal`, `proof_auto`, `proof_manual`, and `goal_check`.

## Freshness

- Main symexec reached the end for `any_int` and generated the target files.
- A temp symexec refresh under the active Coq `.tmp/symexec-freshness/` also reached the end.
- The refreshed `goal`, `proof_auto`, and `goal_check` files matched the active generated files exactly.
- The refreshed non-split manual witness declarations matched the proved manual witness declarations.

## References Read

- Repo/QCP rules: requested CAV verify skill and QCP skill/docs set.
- Current spec: `SeparationLogic/examples/CAV/verify_20260716_23202222961_p092_any_int/deps/p092_any_int.v`.
- Allowed style reference: `QCP_examples/QCP_demos_LLM/sum.c` and `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`.

No contract_program_mismatch_blocker was found.
