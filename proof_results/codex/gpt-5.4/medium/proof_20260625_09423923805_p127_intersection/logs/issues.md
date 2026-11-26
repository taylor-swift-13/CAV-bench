## Issues

- Proof obligations in `p127_intersection_proof_manual.v` were all initially `Admitted` after the required single `symexec` refresh.
  Resolution: replaced every manual admission with real proofs. The resulting proof split was:
  - arithmetic safety witnesses: interval-difference bounds and loop-multiplication bound
  - pure/spatial entailment witnesses: discharged with `entailer!` plus explicit `inter_start` / `inter_end` / `inter_len` reasoning
  - return witnesses: proved `problem_127_spec` by connecting `prime_prefix` to `prime_len`

- The prompt’s literal compile form `cd SeparationLogic && coqc ... -R SeparationLogic SimpleC.SL ...` does not resolve this checkout’s loadpaths correctly here.
  Symptom: `proof_auto.v` import-path failures and `Mem.vo` library-path mismatch.
  Resolution: used the equivalent root-based compilation commands with:
  - `-R SeparationLogic/SeparationLogic SimpleC.SL`
  - `-R SeparationLogic/unifysl Logic`
  - `-R SeparationLogic/sets SetsClass`
  - `-R SeparationLogic/compcert_lib compcert.lib`
  - `-R SeparationLogic/auxlibs AUXLib`
  - `-R SeparationLogic/examples SimpleC.EE`
  - `-R SeparationLogic/StrategyLib SimpleC.StrategyLib`
  - `-R SeparationLogic/Common SimpleC.Common`
  - `-R SeparationLogic/fixedpoints FP`
  - `-R SeparationLogic/MonadLib MonadLib`
  - `-R SeparationLogic/listlib ListLib`
  This compiled `deps -> goal -> proof_auto -> proof_manual -> goal_check` successfully.

- Final handwritten-file audit:
  - `p127_intersection_proof_manual.v`: no `Admitted`, no extra `Axiom`
  - `deps/p127_intersection.v`: no `Admitted`, no extra `Axiom`

Final Result: Success
