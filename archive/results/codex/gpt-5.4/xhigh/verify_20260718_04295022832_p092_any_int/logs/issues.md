# Issues

1. `SeparationLogic/examples/CAV/verify_20260718_04295022832_p092_any_int/p092_any_int_proof_manual.v` was generated with ten unresolved witness proofs:
   `proof_of_any_int_safety_wit_7`, `proof_of_any_int_safety_wit_8`, `proof_of_any_int_safety_wit_9`, and `proof_of_any_int_return_wit_1` through `proof_of_any_int_return_wit_7`.
   Resolution: replaced each `Admitted.` body with direct pure proofs using `pre_process`, `split_pures`, `dump_pre_spatial`, `entailer!`, and `lia`, discharging the goals from `problem_92_pre_z`, `problem_92_math_z`, and `problem_92_spec_z`.

2. The first manual-proof recompilation failed in `proof_of_any_int_return_wit_2` because the proof script over-specified the last arithmetic branch after `lia` had already solved it.
   Resolution: removed the redundant explicit disjunction-closing lines in return witnesses 2, 3, and 4, then recompiled successfully.

3. Official reference proofs read before editing, per the repo verify workflow:
   `SeparationLogic/examples/QCP_demos_LLM/bst_insert_rec_proof_manual.v`
   `SeparationLogic/examples/LLM_bench/Engineering/string/strcmp_proof_manual.v`
   `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`

4. Verification checks completed in the active QCP mirror:
   `linux-binary/symexec` succeeded on `QCP_examples/CAV/verify_20260718_04295022832_p092_any_int/verify_20260718_04295022832_p092_any_int.c`.
   `coqc` succeeded for `deps/p092_any_int.v`, `p092_any_int_goal.v`, `p092_any_int_proof_auto.v`, `p092_any_int_proof_manual.v`, and `p092_any_int_goal_check.v`.
   Text scan found no `Admitted.`, extra `Axiom`, or forbidden-lemma hits in `p092_any_int_proof_manual.v` or `deps/p092_any_int.v`.

Final Result: Success
