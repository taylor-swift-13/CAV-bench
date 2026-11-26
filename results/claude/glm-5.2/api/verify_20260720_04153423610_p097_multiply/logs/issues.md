# Issues — verify_20260720_04153423610_p097_multiply

## Case summary

Target function `p097_multiply` (file `p097_multiply.c`): two integer args, returns
the product of the unit digits of their absolute values:
`return (abs(a)%10)*(abs(b)%10);`.

Helper `abs(x)`: returns `-x` if `x < 0` else `x`. Contract `Ensure __return == Zabs(x)`.

Spec (read-only dep `deps/p097_multiply.v`):
```
Definition problem_97_spec (a b r : Z) : Prop :=
  r = (Z.abs a mod 10) * (Z.abs b mod 10).
```
The Contract and original program semantics agree (no contract_program_mismatch_blocker).

## Annotation

The staged annotation was already complete and correct (no loops, no arrays, no
external predicates beyond `Zabs`/`problem_97_*`). `abs` keeps `INT_MIN < x`
(strict) so `-x` cannot overflow; `multiply` keeps `INT_MIN < a,b` so `Z.abs` of
each fits in int range. No annotation edits were needed. Symexec ran cleanly the
first time and generated all four target `.v` files.

## Manual proof obligations

`p097_multiply_proof_manual.v` had 4 `Admitted.` holes (the `*_split_goal_*`
lemmas ending in `Abort.` are symexec diagnostics, not `VC_Correct` obligations,
and were left untouched per the verify-skill rule that only `Admitted` holes may
be replaced). `proof_auto.v` was not edited.

Key facts established from the codebase:
- `Zabs` is a notation for `Z.abs` (`SeparationLogic/.../IntLib.v`: `Notation 'Zabs' := (Z.abs)`).
- In generated goals `x % y` is `Z.rem` and `x ÷ y` is `Z.quot` (confirmed via
  the `simple_arith` demos which pair `%` with `Z.rem_bound_*`, `Z.quot_rem`,
  `Z.rem_abs`). The spec's `mod` is `Z.modulo`.
- `INT_MIN`/`INT_MAX` unfold transparently to `-2147483648`/`2147483647`, so
  `lia`/`nia` handle them directly.

Discharged obligations:

1. `proof_of_abs_return_wit_1` (`x_pre >= 0 -> x_pre = Zabs x_pre`):
   `pre_process.` (matches the `simple_arith/abs` demo).
2. `proof_of_abs_return_wit_2` (`x_pre < 0 -> -x_pre = Zabs x_pre`):
   `pre_process.` (matches the `simple_arith/abs` demo).
3. `proof_of_multiply_safety_wit_1` (`(retval%10)*(retval_2%10)` in int range):
   `retval = Zabs a_pre`, `retval_2 = Zabs b_pre`, both `>= 0` (via
   `Z.abs_nonneg`); `Z.rem_bound_pos_pos` gives `0 <= retval%10 < 10` and
   `0 <= retval_2%10 < 10`, so the product is in `[0,81]`, well inside
   `[INT_MIN, INT_MAX]`. `entailer!` closes the entailment using the posed
   bounds.
4. `proof_of_multiply_return_wit_1` (`problem_97_spec a_pre b_pre ((retval%10)*(retval_2%10))`):
   after `pre_process; entailer!; unfold problem_97_spec`, the pure goal is
   `Z.rem (Z.abs a_pre) 10 * Z.rem (Z.abs b_pre) 10
      = Z.abs a_pre mod 10 * Z.abs b_pre mod 10`.
   Bridged program `%` (`Z.rem`) to spec `mod` (`Z.modulo`) with
   `Z.rem_mod_nonneg : forall a b, 0 <= a -> 0 < b -> Z.rem a b = a mod b`
   (valid because `Z.abs _ >= 0`), then `reflexivity`.

No helper declarations, `Axiom`, `Admitted.`, `Definition`/`Fixpoint`/`Inductive`/
`Notation` added to `proof_manual.v`. Each obligation uses real proof work from
the case facts (`pre_process`, `entailer!`, `Z.abs_nonneg`, `Z.rem_bound_pos_pos`,
`Z.rem_mod_nonneg`, `lia`, `reflexivity`).

## Reference examples read (failure-point driven)

- `QCP_examples/QCP_demos_LLM/simple_arith/abs.c` and
  `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_{goal,proof_auto,proof_manual}.v`
  — same `abs` function; `pre_process.` discharges both `abs_return_wit` goals.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/{div_test,gcd,exgcd}_proof_manual.v`
  — `pre_process; entailer!; unfold; lia` pattern and `Z.rem_bound_*` usage.
- `SeparationLogic/examples/Applications_human/fme/fme_proof_manual.v`
  — how `INT_MAX`/`INT_MIN` are handled as opaque atoms with `lia`/`nia`.

## Tooling note

`coqc` is invoked from the `SeparationLogic/` subdir per the runner commands; the
bash tool persists `cd`, so each compile was wrapped in a `( cd SeparationLogic && coqc ... )`
subshell with absolute project root to avoid drifting into nested directories.

## Final-check sequence (all exit 0)

`deps/p097_multiply.v` -> `p097_multiply_goal.v` -> `p097_multiply_proof_auto.v`
-> `p097_multiply_proof_manual.v` -> `p097_multiply_goal_check.v`.
