## Issues

1. Initial formal state had no generated target `.v` files and no loop annotation in [verify_20260710_00405317491_p122_add_elements.c](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260710_00405317491_p122_add_elements/verify_20260710_00405317491_p122_add_elements.c:1).
Fix:
Added a predicate-first loop invariant plus loop-head / branch-local assertions so the accumulator tracks `s == sum_two_digit_upto(i, lv)` while preserving `IntArray::full`.

2. The generated return witness could not finish from definitions alone because [deps/p122_add_elements.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260710_00405317491_p122_add_elements/deps/p122_add_elements.v:52) exposes `problem_122_spec` via `filter/sublist/fold_left`, while the invariant uses `sum_two_digit_upto`.
Fix:
Solved inside `proof_of_p122_add_elements_return_wit_1` by a local induction over the prefix, proving the bridge without adding any formal helper file or top-level helper lemma.

3. `vc-proving` could not use the normal repo script pipeline because this run was constrained to the active case workspace and user instructions explicitly ruled out reading `scripts/`.
Fix:
The proving round used serial fallback on scratch manual only; the final formal manual still contains only witness proofs and no helper imports / helper lib edits.

4. Final symexec printed `Warning: manual proof file not updated. file open failed or file already exists.`
Fix:
Expected and acceptable for this case: the existing proved manual file was intentionally preserved while `goal/proof_auto/goal_check` were refreshed.

5. Official references consulted for this case:
- [sum.c](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/sum.c:1)
- [sum_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v:1)
- [house_robber.c](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c:1)
- [house_robber_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v:1)

6. Final check status:
- symexec succeeded to EOF on the formal case.
- dependency-ordered `coqc` succeeded for deps, goal, proof_auto, proof_manual, and goal_check.
- [p122_add_elements_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260710_00405317491_p122_add_elements/p122_add_elements_proof_manual.v:23) contains only 7 witness lemmas; no `Admitted.` and no extra `Axiom`.
- No `common_case_formal_lib` exists for this case, so there was no frozen-prefix/helper-suffix integration step.

7. Cleanup exception:
- All case-owned `.tmp/*` artifacts and case `.aux` files were removed.
- The only residual temp-looking path is `logs/.tmp`, which still contains environment-managed `.agents/.codex` mount points created by the subagent runtime; repeated deletion attempts were blocked with `Device or resource busy`, and no case proof / scratch files remain under the active Coq directory itself.

Final Result: Success
