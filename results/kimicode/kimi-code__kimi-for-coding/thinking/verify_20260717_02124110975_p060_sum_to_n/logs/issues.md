# p060_sum_to_n Verification Issues

## Summary
The case `p060_sum_to_n` verifies the closed-form computation `n*(n+1)/2` against the spec `2*output = n*(n+1)` over natural numbers.

## Issues Encountered

### 1. Manual proof obligation for return witness
The generated `p060_sum_to_n_proof_manual.v` contained `proof_of_sum_to_n_return_wit_1` with an `Admitted` proof body. The witness states:
```
problem_60_spec_z n_pre ((n_pre * (n_pre + 1)) ÷ 2)
```
which expands to the natural-number equality:
```
(2 * Z.to_nat (n_pre * (n_pre + 1) ÷ 2))%nat = (Z.to_nat n_pre * (Z.to_nat n_pre + 1))%nat
```

### 2. Scope/notation confusion
Several proof attempts using `lia`/`nia` failed with "Cannot find witness" because the imported `naive_C_Rules` shadow or wrap the standard arithmetic tactics. The final proof avoids `lia`/`nia` and uses explicit lemmas.

### 3. C-style quotient vs Euclidean division
The generated VC uses `÷` (`Z.quot`). The proof must first establish exact divisibility of `n_pre * (n_pre + 1)` by 2, then relate `Z.quot` to `Z.div` via `Z.quot_div_exact`.

## Resolution
The manual proof was completed by:
- Proving `Z.even (n_pre * (n_pre + 1)) = true` using `Z.even_mul`, `Z.even_succ`, and `Z.orb_even_odd`.
- Converting evenness to `(2 | n_pre * (n_pre + 1))%Z` using `Z.even_spec`.
- Establishing `(n_pre * (n_pre + 1)) ÷ 2 = k` from the witness `n_pre * (n_pre + 1) = 2 * k` using `Z.quot_div_exact` and `Z.div_mul`.
- Bridging `Z.to_nat` over products and sums with `Z2Nat.inj_mul` and `Z2Nat.inj_add`.

The full QCP final-check sequence (symexec → deps → goal → proof_auto → proof_manual → goal_check) passes.
