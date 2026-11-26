# Issues

- None. The active QCP mirror for `p031_is_prime` now passes symexec and the full dependency-ordered `coqc` sequence through `p031_is_prime_goal_check.v`.
- `SeparationLogic/examples/CAV/verify_20260709_23355126902_p031_is_prime/p031_is_prime_proof_manual.v` contains completed witness proofs only, with no `Admitted` and no new top-level `Axiom`.
- Case-generated Coq `.aux` files were removed after the final compile. Residual entries under `logs/.tmp` are sandbox-managed transient mount artifacts, not case proof artifacts.
