# Issues Log — p138_is_equal_to_sum_even

## Case Summary

Direct proof verification of `p138_is_equal_to_sum_even(int n)`.
The function returns 1 if `n` is even and `n >= 8`, else 0.
This captures: n can be written as the sum of exactly 4 positive even numbers
iff n is even and n >= 8 (minimum is 2+2+2+2=8).

## Annotation

No annotation changes were needed. The staged C file already had the correct
function contract:
- `Require: INT_MIN <= n && n <= INT_MAX && emp`
- `Ensure: problem_138_spec(n@pre, __return) && emp`

The staged deps spec (`deps/p138_is_equal_to_sum_even.v`) already defines:
- `problem_138_pre n := True`
- `problem_138_spec n r := r <> 0 <-> 8 <= n /\ n mod 2 = 0`

This is a proper mathematical property definition (not an algorithm mirror).
No loops, no arrays, no helper lemmas needed.

## Symexec

Symexec generated 7 safety witnesses (auto-proved in `proof_auto.v`) and
3 return witnesses (manual, in `proof_manual.v`). No annotation changes
required. Symexec re-run preserves existing `proof_manual.v` proofs.

## Manual Proof — Key Challenge

The 3 return witnesses required bridging C's `%` operator (which QCP maps to
`Z.rem` via `IntLib.v` notation `x % y := Z.rem x y`) with the deps spec's
`n mod 2` (which is Coq's `Z.modulo n 2`).

`Z.rem` uses truncated division (C semantics), `Z.modulo` uses Euclidean
division. For divisor 2, both yield 0 iff n is even, but they differ for
negative odd numbers (Z.rem gives -1, Z.modulo gives 1).

### Solution

Used `Z.rem_divide` and `Z.mod_divide` (both give `... = 0 <-> (2 | n)`)
to bridge:
- `Z.rem n 2 = 0 -> (2 | n)` via `Z.rem_divide`
- `(2 | n) -> Z.modulo n 2 = 0` via `Z.mod_divide`

### Witness Proofs

- **return_wit_1** (odd n, return 0): `0 <> 0 <-> ...` reduces to negation.
  From `Z.rem n 2 <> 0`, derive `Z.modulo n 2 <> 0` via contrapositive of
  the divide lemmas, contradicting the iff's right side.
- **return_wit_2** (even n < 8, return 0): `n < 8` contradicts `8 <= n`
  in the iff's right side. Closed by `lia`.
- **return_wit_3** (even n >= 8, return 1): `1 <> 0` is True, so need
  `8 <= n /\ Z.modulo n 2 = 0`. `8 <= n` from hypothesis; `Z.modulo n 2 = 0`
  from `Z.rem n 2 = 0` via divide lemmas.

## Final Check

- `proof_manual.v`: no `Admitted`, no extra `Axiom`, no forbidden top-level
  definitions. Only 3 witness theorem proofs.
- `deps/p138_is_equal_to_sum_even.v`: no `Admitted`, no `Axiom`.
- Full compilation chain (deps → goal → proof_auto → proof_manual → goal_check)
  passes.
- Source integrity: C contract and executable code unchanged.
- Temp files (.tmp, .aux) cleaned up.
