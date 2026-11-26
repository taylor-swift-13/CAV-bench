# issues

## Resolved

- `p150_x_or_y_proof_manual.v`
  - Filled all 7 admitted witness proofs with real proofs.
  - Arithmetic/invariant witnesses were discharged directly from generated pure facts.
  - The two return witnesses were proved by converting the loop invariant into prime/composite facts using `Coq.ZArith.Znumtheory`.

- compile-path quirk
  - The runner prompt's `cd SeparationLogic && coqc ... examples/.../p150_x_or_y_proof_auto.v` form reported a logical-path lookup failure for `SimpleC.EE.CAV.proof_20260625_14583225526_p150_x_or_y.p150_x_or_y_goal`.
  - The equivalent root-invoked compile commands with `-R SeparationLogic/examples SimpleC.EE` succeeded sequentially for `deps -> goal -> proof_auto -> proof_manual -> goal_check`.

## Final audit

- `p150_x_or_y_proof_manual.v` contains no `Admitted.` and no `Axiom`.
- `deps/p150_x_or_y.v` was left unchanged.
- No annotation change was needed; `symexec` was run exactly once.
