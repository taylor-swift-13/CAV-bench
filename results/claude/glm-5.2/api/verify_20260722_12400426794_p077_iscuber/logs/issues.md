# Issues — verify_20260722_12400426794_p077_iscuber

## Case

`p077_iscuber` — verify whether an integer `a` is a perfect cube by scanning
`i = 0, 1, 2, ...` while `i*i*i <= abs(a)` and returning 1 iff `i*i*i == abs(a)`,
else 0 after the loop.

Contract (unchanged):
- `Require: -2146689000 <= a && a <= 2146689000 && emp`
- `Ensure: problem_77_spec_z(a@pre, __return) && emp`

`problem_77_spec_z a r := r <> 0 <-> (exists x, a = x * x * x)` (from read-only
deps `p077_iscuber.v`). The bound `2146689000 = 1290^3` is exactly the cube root
that keeps `i` in `[0, 1290]` and `i*i*i` within `INT_MAX`, so the loop has no
signed-overflow on the reachable paths.

## Issue 1 — loop had no invariant (symexec blocked)

- Symptom: `fatal error: ... Lack of assertions in some paths for the loop!`
  at the `for` line; the four target `.v` files were emitted empty.
- Cause: the staged `.c` had only the function `Require`/`Ensure`; the loop
  carried no `Inv Assert`, so symbolic execution could not establish a loop
  frame.
- Fix: added a single `Inv Assert` before the `for` (only verification
  annotation; original C and contract untouched):
  ```
  a == a@pre && -2146689000 <= a && a <= 2146689000 &&
  0 <= i && i <= 1290 &&
  (forall (j: Z), (0 <= j && j < i) => (j * j * j != Zabs(a)))
  ```
  `0 <= i <= 1290` bounds `i*i*i` away from `INT_MAX` (discharges the
  `i*i*i`/`i*i` overflow safety VCs that live in `proof_auto.v`); the `forall`
  records "no cube root found in `[0, i)`" so the exit path can conclude
  non-cube.

## Issue 2 — annotation syntax

- `j * j * j <> Zabs(a)` → `bison: syntax error, unexpected PT_GREATER`.
  QCP lexes `<>` as `<` then `>`; C annotations use `!=` for disequality.
  Fixed by using `!=`.
- `0 <= j && j < i -> ...` → `No such member 'j'`: `->` is parsed as the C
  pointer-member-access operator. QCP annotations use `=>` for implication
  (as in the bubble-sort / sum demos). Fixed by using `=>`.

## Issue 3 — empty `proof_manual.v` not regenerated

- Symptom: after the first successful symexec, `p077_iscuber_proof_manual.v`
  stayed at 0 bytes with `Warning: manual proof file not updated. file open
  failed or file already exists.`
- Cause: symexec refuses to overwrite an existing manual proof file (to protect
  hand-written proofs). A 0-byte leftover from the failed run was blocking it.
- Fix: removed the empty file and re-ran symexec; the 5 `Admitted` manual
  obligations were generated.

## Issue 4 — manual proof obligations (proof_manual.v)

Five `Admitted` obligations to discharge (the `_split_goal_*` lemmas are
QCP diagnostics, left as `Abort.`):

1. `abs_return_wit_1` (`x>=0 -> x = Zabs x`) and `abs_return_wit_2`
   (`x<0 -> -x = Zabs x`): solved by `pre_process.` (matches the
   `simple_arith/abs` demo).
2. `iscuber_entail_wit_2` (preservation): from `i^3 <> Zabs a` (body did not
   return) and `i^3 <= Zabs a` (condition held), prove the invariant at `i+1`.
   - `i+1 <= 1290`: `i^3 < Zabs a <= 2146689000 = 1290^3` with `0 <= i` ⇒
     `i < 1290`. Discharged by `nia` (verified that `nia` proves
     `0 <= i -> i*i*i < 2146689000 -> i+1 <= 1290`).
   - `forall j < i+1`: `j < i` uses the old invariant; `j = i` uses
     `i^3 <> Zabs a`. Plain `lia` after a `Z_lt_le_dec` case split.
3. `iscuber_return_wit_1` (exit, return 0 ⇒ not a cube): prove
   `~ exists x, a = x^3`. If `a = x^3` then `Zabs a = (Zabs x)^3 = y^3`
   (`y = Zabs x >= 0`, via `Z.abs_mul` twice). The exit gives `i^3 > Zabs a`,
   so `i^3 > y^3`; strict cube monotonicity gives `i > y`, hence `0 <= y < i`,
   and the invariant at `j = y` yields `y^3 <> Zabs a`, contradicting
   `Zabs a = y^3`.
   - `nia` could prove `i <= 1290 -> i^3 <= 1290^3` (one variable + constant)
     but NOT two-variable cube monotonicity `0 <= i -> 0 <= y -> i^3 > y^3 -> i > y`.
     Worked around by inlining a helper `assert` that decomposes
     `v^3 - u^3 = (v-u)(v^2 + v*u + u^2)` (both factors `>= 0`, each provable)
     and lets `nia` finish.
4. `iscuber_return_wit_2` (found, return 1 ⇒ is a cube): prove
   `exists x, a = x^3`. From `i^3 = Zabs a` and `0 <= i`: if `a >= 0`,
   `Zabs a = a` so witness `x = i` (`lia`); if `a < 0`, `Zabs a = -a` so
   `a = -(i^3) = (-i)^3`, witness `x = -i` (`ring`).

Key reused facts: `Zabs` is a notation for `Z.abs` (defined in
`SeparationLogic/SeparationLogic/IntLib.v`); `lia`/`nia` handle it.
`1290 * 1290 * 1290 = 2146689000`.

## Issue 5 — shell quoting of the empty `-Q ... ''` load path

- Passing the coqc args through a bash variable mangled the `''` empty logical
  prefix into a literal `''` token (`Invalid character '`). Fixed by invoking
  `coqc` with the load paths inlined verbatim (the exact command from the
  runner prompt), not via a variable.

## Outcome

All manual obligations genuinely discharged (`Qed.`, no `Admitted`/`Axiom`).
`proof_auto.v` left untouched (its `Admitted` safety/partial-solve wits are
normal QCP-generated output, per the verify skill). Full final-check sequence
(deps → goal → proof_auto → proof_manual → goal_check) compiles clean.

No `contract_program_mismatch_blocker`: the contract and program agree; the
bound `2146689000 = 1290^3` is exactly what makes the search loop sound and
overflow-free.
