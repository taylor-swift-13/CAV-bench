## Issues

- `goal.v` compile initially failed before manual proof because bare `Require Import p102_choose_num` matched multiple compiled `p102_choose_num.vo` files from different CAV workspaces under `SeparationLogic/examples/CAV/*/deps/`. Resolution: keep the case source unchanged and patch the case-local [run_audit.sh](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260613_12364925409_p102_choose_num/run_audit.sh) to compile inside a case-local `.tmp/audit_coq` sandbox that contains only this case's copied `.v` files plus symlinked shared libraries.
- `p102_choose_num_proof_manual.v` initially failed because the generated `%` facts are `Z.rem`-based while the first proof draft used unavailable `Z.mod2_*` lemmas and later mixed `Z.mod` with `Z.rem`. Resolution: rewrite the five return witnesses using only available Coq 8.20 lemmas (`Z.Even_or_Odd`, `Z.rem_mod_nonneg`, `Z.div_mod`, `Z.even_even`, `Z.even_odd`, `Z.mod_add`, `Z.mod_small`, `lia`).
- Reference examples/docs actually used:
  - `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_goal.v`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v`
  - `QCP_examples/QCP_demos_LLM/simple_arith/max3.c`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/max3_goal.v`
  - `tutorial/T2-pre-post-condition.md`
  - `tutorial/T3-assertion-and-invariant.md`
  - `tutorial/T4-symbolic-execution.md`
- Residual cleanup note: the case-local compile sandbox under `SeparationLogic/examples/CAV/verify_20260613_12364925409_p102_choose_num/.tmp` and generated `.aux` files were removed. `logs/.tmp` still contains tool-managed mount directories (`.agents`, `.codex`, `codex-bwrap-synthetic-mount-targets-*`) that were busy and not removable from this session.

Final Result: Success
