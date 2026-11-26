# Issues

## 1. Generated `proof_manual.v` contained unresolved stubs

- Symptom: `p097_multiply_proof_manual.v` was generated with `Abort.` split goals and `Admitted.` wrapper lemmas for `abs_return`, `multiply_safety_wit_1`, and `multiply_return_wit_1`.
- Resolution: Replaced all stubs with real proofs in `SeparationLogic/examples/CAV/verify_20260717_14295426393_p097_multiply/p097_multiply_proof_manual.v`.

## 2. Safety proof initially used the wrong arithmetic model

- Symptom: early proof attempts treated generated `%` goals as Coq `mod` goals, which failed in the safety witnesses.
- Resolution: switched to the QCP-generated remainder interpretation and used `Z.rem_bound_pos_pos (Zabs a_pre) 10` / `Z.rem_bound_pos_pos (Zabs b_pre) 10` after `subst`, then closed the entailments with `entailer!`.

## 3. Combined safety witness needed the same packaging pattern as nearby CAV cases

- Symptom: directly reproving both conjuncts inside `proof_of_multiply_safety_wit_1` left brittle branch-local failures.
- Resolution: reused the already-proved split lemmas via:
  `split_pures.`
  then `exact (proof_of_multiply_safety_wit_1_split_goal_1 ...)`
  and `exact (proof_of_multiply_safety_wit_1_split_goal_2 ...)`.

## 4. Return proof required bridging generated `%` to contract `mod`

- Symptom: after `subst` and `unfold problem_97_spec`, the goal compared `Zabs a_pre % 10` / `Zabs b_pre % 10` against the contract’s `mod` terms.
- Resolution: used `Z.rem_mod_nonneg` twice in `proof_of_multiply_return_wit_1_split_goal_1`, relying on nonnegativity of `Zabs` and positivity of `10`. The wrapper lemma then delegated through `aggressive_pre_process` to that split proof.

## 5. Official references actually used

- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/delta_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v`
- `SeparationLogic/examples/CAV/proof_20260716_20522322799_p092_any_int/p092_any_int_proof_manual.v`

Final Result: Success
