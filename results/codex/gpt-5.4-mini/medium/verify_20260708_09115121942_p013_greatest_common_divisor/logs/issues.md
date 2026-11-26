# Issues

- `p013_greatest_common_divisor_proof_manual.v` initially failed on the return witnesses because the spec is modulo-based, not divisibility-based.
- The proof was repaired by proving the exact modulo conjuncts with `Z.mod_divide` and `Z.gcd_divide_l` / `Z.gcd_divide_r`, and by fixing the second gcd rewrite orientation for the `a mod b = 0` branch.
- No remaining contract-program mismatch blocker was found.
