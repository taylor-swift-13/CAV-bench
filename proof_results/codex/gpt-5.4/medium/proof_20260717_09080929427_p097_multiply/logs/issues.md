# Issues

- Symexec was required to run exactly once from `QualifiedCProgramming/`; it succeeded on the first run and generated the target Coq files.
- The main proof-side issue was that generated `%` expressions in `p097_multiply_proof_manual.v` were `Z.rem`, while the staged spec in `deps/p097_multiply.v` uses `mod`. The manual proof resolves this with `Z.rem_bound_pos` for safety bounds and `Z.rem_mod_nonneg` for the return-spec bridge.
- No annotation or contract blocker was encountered. The staged C, contracts, executable C, generated non-manual files, and `deps/` file remained unchanged.
- Official proof reference actually read during proof work:
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v`

Final Result: Success
