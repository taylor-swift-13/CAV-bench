# Issues

- Initial state: `SeparationLogic/examples/CAV/verify_20260717_14034416650_p071_triangle_area/p071_triangle_area_proof_manual.v` contained only `Admitted.` target witnesses plus generated `_split_goal_` lemmas ending in `Abort.`.
- First manual-proof repair attempt failed at `proof_of_triangle_area_safety_wit_28` during `coqc` because the large radicand-bound witness was not discharged by the initial `entailer!`-based script.
- Resolution: rewrote the manual file so it contains only the actual target witness lemmas, with real proofs for all of them. The large arithmetic bounds (`safety_wit_28` to `safety_wit_30`) were proved using `pre_process`, `split_pures`, and direct extraction of the corresponding bound facts from `problem_71_pre_z`. The return witnesses were proved by unfolding `problem_71_spec_z`, `valid_triangle_71_z`, and `heron_radicand_71_z` as needed.
- References read during repair:
  - `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
  - `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`
- No `contract_program_mismatch_blocker` was found. The staged contract is consistent with the staged C program: valid triangles return the integer Heron radicand `16 * area^2`, and invalid triangles return `-1`.

Final Result: Success
