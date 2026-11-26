# Issues — p013_greatest_common_divisor

## Summary
Case verified successfully. The staged C annotation (function `Require`/`Ensure`
plus the `while` loop `Inv`) was already complete and correct; no annotation edits
were needed. symexec succeeded on the original annotated program, and all four
manual VC obligations were discharged with real proofs in `proof_manual.v`.
No `contract_program_mismatch_blocker`.

## Program / contract (unchanged)
- Euclidean algorithm: swap so `a >= b`, then `a = a % b`, return `b` when `a % b == 0`.
- `Require problem_13_pre(a,b) && a>0 && b>0 && int-range`; `Ensure problem_13_spec(a@pre,b@pre,__return)`.
- Loop `Inv Zgcd(a,b) == Zgcd(a@pre,b@pre) && a>0 && b>0` (predicate-first: the mathematical
  gcd-preservation invariant, not an algorithm mirror).

## Key facts established while working
- `%` in QCP maps to `Z.rem` (`Notation "x % y" := (Z.rem x y)` in `SeparationLogic/SeparationLogic/IntLib.v`).
- `Zgcd` is a notation for `Z.gcd`, defined `Notation "'Zgcd'" := (Z.gcd)` in the same `IntLib.v`
  (part of `SimpleC.SL`), imported by the generated `_goal.v`. It does NOT come from plain `ZArith`
  in Coq 8.20; a bare `Require Import ZArith` probe fails to resolve `Zgcd`. The deps file
  `deps/p013_greatest_common_divisor.v` only defines `problem_13_pre` / `problem_13_spec`; `Zgcd`
  resolves through the SL import chain, so the goal file compiles.

## VC obligations proved in proof_manual.v (all `Qed`, no admit/axiom/abort)
- `entail_wit_2_1` / `entail_wit_2_2` (loop back-edge, both branches): chose the pure
  (`TT && emp`) disjunct via `right`, then `Z.gcd_rem` (`Z.gcd (Z.rem a b) b = Z.gcd b a`)
  + `Z.gcd_comm` to preserve `Zgcd`, and `Z.rem_bound_pos_pos` for `(a%b) > 0`.
- `return_wit_1` / `return_wit_2`: `Z.rem _ _ = 0` ⇒ returned value `= Z.gcd a_pre b_pre`
  (via `Z.gcd_rem` + `Z.gcd_0_l` + `Z.abs_eq`), then applied helper `problem_13_spec_gcd`.
- Helper lemmas (fully proved, used by the return witnesses):
  - `Zgcd_pos_l : a>0 -> Z.gcd a b > 0` (via `Z.gcd_eq_0_l`, `Z.gcd_nonneg`).
  - `problem_13_spec_gcd : a>0 -> b>0 -> problem_13_spec a b (Z.gcd a b)`
    (via `Z.gcd_divide_l/r`, `Z.gcd_greatest`, `Z.mod_divide`, `Z.divide_pos_le`).

## Diagnosis notes
- First compile of `entail_wit_2_1` failed ("Cannot find witness" at the trailing `lia`).
  Root cause: after `entailer!` the two pure subgoals are produced in reversed order
  (gcd-equation first, `> 0` second). Fixed by swapping the two proof bullets. Same fix
  applied to `entail_wit_2_2`.

## proof_auto.v
Left untouched. It is normal QCP-generated output: `safety_wit_1..5` and `entail_wit_1`
are `Proof. Admitted.` — identical style to the reference demo
`examples/QCP_demos_human/simple_arith/gcd_proof_auto.v`. Manual burden is only in
`proof_manual.v`.

## Reference examples read
- `QCP_examples/QCP_demos_human/simple_arith/gcd.c` and its
  `SeparationLogic/examples/QCP_demos_human/simple_arith/gcd_{goal,proof_manual,proof_auto}.v`
  (Zgcd/Z.gcd handling, `Z.gcd_rem`/`Z.gcd_0_r` usage).
- `SeparationLogic/examples/QCP_demos_LLM/two_d_int_array_proof_manual.v`
  (`\/`-disjunction + `_split_goal_*` Abort scaffolding, `pre_process`/`entailer!` pattern).

## Final-check
Dependency-ordered `coqc` (deps → goal → proof_auto → proof_manual → goal_check)
all EXIT 0, including a clean rebuild after deleting all `.vo/.glob`.
