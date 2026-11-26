# Issues

1. Initial symexec failure
   Symptom: `Error: Lack of assertions in some paths for the loop!` at `QCP_examples/CAV/verify_20260717_1444371726_p133_sum_squares/verify_20260717_1444371726_p133_sum_squares.c:25`.
   Resolution: added a loop invariant preserving `numerators@pre`, `denominators@pre`, `size@pre`, both `IntArray::full` resources, and the case predicate `problem_133_prefix_z(nums, dens, i, sum)`.

2. Missing manual VC proofs
   Symptom: `p133_sum_squares_goal_check.v` first failed with `The field proof_of_sum_squares_safety_wit_3 is missing`.
   Resolution: filled the remaining manual witness proofs in `SeparationLogic/examples/CAV/verify_20260717_1444371726_p133_sum_squares/p133_sum_squares_proof_manual.v` for:
   `proof_of_sum_squares_safety_wit_3`
   `proof_of_sum_squares_safety_wit_4`
   `proof_of_sum_squares_safety_wit_6`
   `proof_of_sum_squares_safety_wit_8`
   `proof_of_sum_squares_safety_wit_9`
   `proof_of_sum_squares_safety_wit_10`
   `proof_of_sum_squares_safety_wit_11`
   `proof_of_sum_squares_entail_wit_1`
   `proof_of_sum_squares_entail_wit_2_1`
   `proof_of_sum_squares_entail_wit_2_2`
   `proof_of_sum_squares_return_wit_1`

3. Duplicate proof label collision
   Symptom: `p133_sum_squares_goal_check.v` later failed with `The label proof_of_sum_squares_partial_solve_wit_1 is already declared`.
   Resolution: removed duplicate `partial_solve` lemmas from `p133_sum_squares_proof_manual.v` and relied on the already-generated `p133_sum_squares_proof_auto.v` entries.

4. Example and reference files actually read
   Official examples:
   `QCP_examples/QCP_demos_LLM/sum.c`
   `QCP_examples/QCP_demos_LLM/array_cases.c`
   `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
   `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`
   `SeparationLogic/examples/QCP_demos_human/sum_proof_manual.v`
   QCP docs:
   `.agents/skills/annotation-filling/docs/annotation-guide.md`
   `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
   `.agents/skills/annotation-filling/docs/array-string-guide.md`
   `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
   `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
   `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
   `.agents/skills/final-check/docs/final-check-guide.md`

5. Final status
   `symexec` passed.
   `deps/p133_sum_squares.v` compiled.
   `p133_sum_squares_goal.v` compiled.
   `p133_sum_squares_proof_auto.v` compiled.
   `p133_sum_squares_proof_manual.v` compiled.
   `p133_sum_squares_goal_check.v` compiled.

Final Result: Success
