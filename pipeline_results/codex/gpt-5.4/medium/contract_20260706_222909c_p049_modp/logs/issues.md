RTE/UB audit:
- Added the precondition `0 <= n && 1 < p` to exclude negative exponents and modulo-by-zero / negative-modulus cases.
- Rewrote the loop update to `long long` arithmetic so the intermediate `out * 2` cannot trigger signed `int` overflow while preserving the intended `2^n mod p` computation for the admitted inputs.
- Kept `p <= INT_MAX` and `n <= INT_MAX` explicit in the contract for integer-range clarity.

Spec and implementation notes:
- Introduced a definition-only companion Coq function `pow2_mod` in `../mid/humaneval/p049_modp.v` so the function contract states the mathematical effect directly instead of mirroring the C loop.
- Strengthened the admissible modulus to `p > 1`; this avoids the `n == 0, p == 1` mismatch between the raw loop's return value `1` and the mathematical meaning of `2^0 mod 1`.

Gate status:
- `coqc ../mid/humaneval/p049_modp.v`: passed.
- `check_spec_wellformed ../mid/humaneval/p049_modp.c`: blocked by environment; the command is not available in the login shell, under `opam exec`, or via `opam exec -- dune exec --root .. -- ...`.
