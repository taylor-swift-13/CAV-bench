## Issues

1. `symexec` initially failed at `strlen(s)` because the call site had no `where` binding for the callee spec variables.
   - Fix: added `/*@ where l = l, n = n*/` on the `strlen` call.
   - Reference: `QCP_examples/QCP_demos_LLM/kmp_rel.c`.

2. `symexec` then failed on the `for` loop with `Lack of assertions in some paths for the loop`.
   - Fix: added a predicate-first loop invariant that tracks:
     - processed prefix length `i`
     - witness list `u`
     - pointwise uppercase-or-zero relation between `l` and `u`
     - `ret == sum(u)`
   - Reference: `QCP_examples/QCP_demos_LLM/sum.c`.

3. `goal_check` failed because manual proofs were missing.
   - Missing witnesses discharged in `p066_digitSum_proof_manual.v`:
     - `proof_of_p066_digitSum_safety_wit_5`
     - `proof_of_p066_digitSum_entail_wit_1`
     - `proof_of_p066_digitSum_entail_wit_2_1`
     - `proof_of_p066_digitSum_entail_wit_2_2`
     - `proof_of_p066_digitSum_entail_wit_2_3`
     - `proof_of_p066_digitSum_return_wit_1`
   - Main proof ingredients:
     - `sum_bound`
     - `sum_app`
     - `Zlength_app_cons`
     - `app_Znth1`
     - `app_Znth2`
   - Reference: `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`.

4. Final cleanup removed generated `.aux` files. The exec sandbox may recreate tool-managed entries under `logs/.tmp/codex-bwrap-synthetic-mount-targets-1000/`; these are not proof artifacts and were not used by the case.
