# Issues for p049_modp

## Summary
All manual proof obligations in `p049_modp_proof_manual.v` were discharged and the QCP final-check sequence completes successfully.

## Issues encountered

1. Generated proof manual had admitted/abort obligations
   - Symexec generated `p049_modp_proof_manual.v` with all manual witness lemmas as `Admitted` and split-goal lemmas as `Abort`.
   - Resolution: filled real proofs for every `Lemma` in the file.

2. C remainder operator `%` is `Z.rem`, not `Z.modulo`
   - The generated VC uses `%` (defined in `SeparationLogic/IntLib.v` as `Z.rem`).
   - The staged spec `problem_49_spec` uses `2 ^ n mod p` (`Z.modulo`).
   - For positive operands the two coincide, but they are not convertible, so the return witness needed an explicit bridge.
   - Resolution: used `Z.rem_mod_nonneg` to rewrite `2 ^ n % p` to `2 ^ n mod p` in the return proof.

3. Integer bound reasoning for the loop-body multiplication
   - `safety_wit_5` requires showing `out * 2` stays within `[INT_MIN, INT_MAX]`.
   - Resolution: used `Z.rem_bound_pos_pos` with the hypothesis `p_pre * 2 <= INT_MAX` and `0 <= out < p_pre` to bound `out * 2`.

4. Modular exponent step invariant
   - `entail_wit_2` requires `(out * 2) % p = 2 ^ (i + 1) % p` given `out = 2 ^ i % p`.
   - Resolution: used `Z.mul_rem_idemp_l`, `Z.pow_add_r`, and `Z.pow_1_r`.

## Commands run (all from QualifiedCProgramming)

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260707_1847352453_p049_modp/p049_modp_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260707_1847352453_p049_modp/p049_modp_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260707_1847352453_p049_modp/p049_modp_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260707_1847352453_p049_modp -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260707_1847352453_p049_modp/verify_20260707_1847352453_p049_modp.c --no-exec-info

cd SeparationLogic && coqc ... examples/CAV/verify_20260707_1847352453_p049_modp/deps/p049_modp.v
cd SeparationLogic && coqc ... examples/CAV/verify_20260707_1847352453_p049_modp/p049_modp_goal.v
cd SeparationLogic && coqc ... examples/CAV/verify_20260707_1847352453_p049_modp/p049_modp_proof_auto.v
cd SeparationLogic && coqc ... examples/CAV/verify_20260707_1847352453_p049_modp/p049_modp_proof_manual.v
cd SeparationLogic && coqc ... examples/CAV/verify_20260707_1847352453_p049_modp/p049_modp_goal_check.v
```

All commands succeeded.

Final Result: Success
