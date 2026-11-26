# Issues

- No contract/program mismatch found. The original program behavior and staged contract were preserved.
- `qcp-mcp` was not available in this environment, so annotation validation used isolated scratch C plus QCP `symexec` before integrating into the active annotated C.
- The normal broad final Coq load path (`-R examples SimpleC.EE`) exposed unrelated CAV case `string_bridge.vo` artifacts with the same bare logical name. The active mirror was validated with dependency-ordered `coqc` using a narrowed case mapping plus the staged bare deps path, preserving the same generated target and dependency files.
- Manual obligations required mathematical helper lemmas about `collect_lower`, `mem_zb`, and `count_distinct_lower_upto`. These helpers were proved in `p016_count_distinct_characters_lib.v`; `p016_count_distinct_characters_proof_manual.v` contains only witness lemmas.

# Resolution

- Added loop invariants and assertions for the outer scan, inner seen-state scan, lowercase normalization, and count update.
- Regenerated QCP goal, proof-auto, proof-manual, and goal-check files with `symexec`.
- Discharged all manual VC obligations without `Admitted` or new `Axiom`.
- Final Coq compile succeeded for staged deps, helper lib, generated goal, proof-auto, proof-manual, and goal-check.
