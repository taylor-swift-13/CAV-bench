# Issues Log: p024_largest_divisor

## Overview
Case `p024_largest_divisor` verifies a C function that returns the largest proper divisor of `n` (or `1` if `n` is prime). The contract uses `problem_24_pre_z` / `problem_24_spec_z` defined in `deps/p024_largest_divisor.v` over `nat` arithmetic.

## Issues Encountered and Resolution

1. **Matching C remainder semantics in Rocq**
   - The generated VC uses the `%` notation, which resolves to `Z.rem` (truncating remainder) in the `sac` scope, not `Z.modulo`.
   - Initial proof attempts used `Z.modulo`/`mod` and failed to unify with the `%` hypotheses.
   - Fix: use `Z.rem` explicitly for remainder goals and `Z.quot` for C integer division; use `Z.quot_exact`, `Z.quot_unique_exact`, and `Z.rem_eq` to relate divisibility and equality.

2. **Connecting `nat` mod hypothesis to `Z.rem`**
   - The universal quantifiers in `problem_24_spec` are over `nat`, while the invariant and VC use `Z`.
   - Fix: convert the nat divisor `i0` to `j := Z.of_nat i0`, then show `Z.rem n_pre j = 0` using `Nat2Z.inj_mod`, `Z2Nat.id`, and `Z.rem_mod_nonneg` (all operands are non-negative).

3. **No-divisor reasoning for the prime / composite return paths**
   - For `return 1` (no divisor found): had to prove that if no divisor exists below `i` and `i*i > n`, then no divisor exists in `[2, n)`.
   - For `return n/i` (first divisor found): had to prove any other proper divisor `d` is at most `n/i`.
   - Fix: both proofs use the co-divisor `q := n_pre ÷ j`. Minimality of `i` (from the invariant) forces `q >= i`, which gives the needed bound `j <= n_pre ÷ i` via `Z.quot_le_compat_l`.

4. **Avoiding helper lemmas in `proof_manual.v`**
   - The case has no writable `common_case_formal_lib` (deps are read-only), so all arithmetic facts were inlined in the witness proofs to keep `proof_manual.v` free of top-level helper lemmas.

## Final Status
- Symbolic execution succeeded.
- Dependency-ordered `coqc` sequence (`deps` → `goal` → `proof_auto` → `proof_manual` → `goal_check`) passes.
- `run_audit.sh` source-integrity and compile check passes.
- `p024_largest_divisor_proof_manual.v` contains no `Admitted` or extra `Axiom` and no forbidden lemma.
