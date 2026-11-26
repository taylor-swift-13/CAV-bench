# Issues — p059_largest_prime_factor

Case: `verify_20260720_05575716473_p059_largest_prime_factor`
Target function: `largest_prime_factor` (largest prime factor via trial division up to sqrt(n)).

## Program / contract (unchanged)
```c
int largest_prime_factor(int n){
    int i;
    for (i=2;i<=n/i;i++)
    while (n%i==0 && n>i)  n=n/i;
    return n;
}
```
Contract (`Require`/`Ensure`) kept verbatim. The deps spec (`problem_59_pre`,
`problem_59_spec`, `lpf_inv`, `lpf_while_inv`) is read-only and was not modified.
The contract is sound: the algorithm returns the largest prime factor of `n@pre`
(verified by tracing 13195 -> 29, 2048 -> 2, and by the return-proof argument
below). No `contract_program_mismatch_blocker`.

## Issue 1 — C annotation had no loop invariants
The staged C file declared `lpf_inv` / `lpf_while_inv` as `Extern Coq` but used
them in no `Inv Assert`, so symexec had no loop facts.
Fix: added two `Inv Assert` (bounds + the deps predicates):
- for-loop: `2 <= n@pre && n@pre <= 2147483647 && 2 <= n && n <= n@pre && 2 <= i && lpf_inv(n@pre, n, i)`
- while-loop: `... && lpf_while_inv(n@pre, n, i)`
symexec then succeeded and generated goal/proof_auto/proof_manual/goal_check.

## Issue 2 — Manual witnesses need real number theory; deps ships no helpers
Generated manual obligations (proof_manual.v): `safety_wit_5`, `safety_wit_6`,
`entail_wit_1`, `entail_wit_2`, `entail_wit_3_1`, `entail_wit_3_2`,
`entail_wit_4`, `return_wit_1`. The deps spec is read-only and contains no
helper lemmas, so the fully-proved number-theory helpers were placed in
`proof_manual.v` (all `Qed.`, no `Admitted`/`Axiom`):
- `exists_prime_divisor` (every k>=2 has a prime divisor; well-founded induction
  on `Z.lt` + `not_prime_divide` + `Z.divide_trans`),
- `composite_has_small_divisor` / `small_prime_factor` (composite n has a prime
  factor p with p*p <= n),
- `quot_eq_div` (bridge `÷` -> `/` for positive operands),
- `i_le_div_implies_sq` / `i_gt_div_implies_sq` (`i<=n/i -> i*i<=n`,
  `i>n/i -> i*i>n`; via `Z.div_mod` + `Z.mod_pos_bound` + `nia`).
Each witness is discharged with genuine proof work using these + `Znumtheory`
(`prime_dec`, `prime_mult`, `prime_div_prime`, `prime_ge_2`, `not_prime_divide`,
`Z.divide_trans`, `Z.divide_pos_le`, `Z.mod_divide`).

## Issue 3 — C division `÷`/`%` are `Z.quot`/`Z.rem`, not `Z.div`/`Z.modulo`
The generated witnesses use `n ÷ i` = `Z.quot` (truncated) and `n % i` =
`Z.rem`, which are different operators from Coq's floored `Z.div`/`Z.modulo`
used inside `lpf_inv` (`n_pre mod n`). For positive operands they coincide.
Bridges used:
- `Zquotrem_Zdiv_eucl_pos` (via `quot_eq_div`) to feed `i <= n ÷ i` / `i > n ÷ i`
  into the `Z.div`-based square lemmas,
- `Z.quot_exact` for `n % i = 0 -> n = i * (n ÷ i)` (entail_wit_4),
- `Z.rem_divide` for `n % i = 0 <-> (i | n)` (entail_wit_3_1 / 3_2),
- `Z.mod_divide` for the `n_pre mod n = 0 <-> (n | n_pre)` facts coming from
  `lpf_inv` (which genuinely uses `Z.modulo`).

## Issue 4 — `>=` (Z.ge) vs `<=` (Z.le) representation mismatch
`lpf_inv`/`lpf_while_inv` are written with `n >= 2` (Z.ge); the generated
hypotheses and helper lemmas use `2 <= n` (Z.le). They are logically equal but
not definitionally equal, so `exact` failed. Used `lia` to bridge wherever a
`>=` goal met a `<=` fact (entail_wit_1 first conjunct, entail_wit_4 `n÷i >= 2`,
return_wit_1 `small_prime_factor` argument, `Hc5` `q >= i` premise).

## Issue 5 — `entailer!` yields multiple top-level goals; `assert` is goal-local
`entailer!` leaves the conjuncts of the entailment as separate top-level goals,
and `assert` only adds to the FIRST goal's context. In `entail_wit_4`, facts
asserted before `repeat split` were visible to the `lpf_while_inv` conjuncts
(first goal) but NOT to the trailing `(n÷i) <= n_pre` / `2 <= n÷i` goals.
Fix: made those two bullets self-contained, re-deriving `(n÷i) | n` and
`n = i*(n÷i)` from the stable `PreH*` via `Z.quot_exact`.

## Issue 6 — `repeat split` over-splits the transparent `prime` definition
`problem_59_spec` has `prime n` as a head conjunct; `repeat split` unfolds and
splits `prime n`. Used single `split` for the spec (and `small_prime_factor`'s
conclusion) instead. Also the spec's `forall q, (prime q /\ (q | n_pre)) -> ...`
has a conjunctive premise — destructured with `intros q [Hq Hdqnpre]`.

## Issue 7 — `safety_wit_5/6` are manual (not auto) but trivial
These i++ overflow witnesses live in proof_manual.v. `lpf_while_inv` already
contains `i + 1 <= 2147483647`, so each is `left; pre_process; entailer!` then
`unfold lpf_while_inv in PreH*; destruct ...; exact Hia` (the `INT_MIN <= i+1`
half is discharged automatically by `entailer!`).

## Resolution
- All 8 manual witnesses proved with `Qed.` (no `Admitted`/`Axiom`/`Abort` in
  proof_manual.v; the `Axioms` token there is only the `AUXLib.Axioms` module
  name in a `Require Import`).
- proof_auto.v left untouched (5 safety wits `Admitted`, per QCP convention).
- Full dependency-ordered final-check (deps -> goal -> proof_auto ->
  proof_manual -> goal_check) compiles cleanly; all 4 target `.vo` produced.
- Original executable C and function contract preserved; only `Inv Assert`
  verification annotations were added.
