# issues.md — verify_20260720_0350465096_p060_sum_to_n

## Case summary

- Target function: `sum_to_n(int n) { return n*(n+1)/2; }`
- Contract (unchanged):
  - `Require: problem_60_pre_z(n) && 1 <= n && n <= 46340 && emp`
  - `Ensure: problem_60_spec_z(n@pre, __return) && emp`
- Spec (read-only `deps/p060_sum_to_n.v`): `problem_60_spec (n output : nat) := 2 * output = n*(n+1)`,
  adapted to Z via `problem_60_spec_z n r := problem_60_spec (Z.to_nat n) (Z.to_nat r)`.
- The C implementation and function contract were NOT modified. Only
  `p060_sum_to_n_proof_manual.v` was edited (real proofs replacing the generated
  `Abort.` / `Admitted.` holes). `*_goal.v`, `*_proof_auto.v`, `*_goal_check.v`
  were left as symexec generated them.

## Generated proof obligations

symexec produced two manual obligations in `p060_sum_to_n_proof_manual.v`:

1. `proof_of_sum_to_n_return_wit_1_split_goal_1` (was `Abort.`): the pure goal
   `forall n_pre (PreH1: problem_60_pre_z n_pre) (PreH2: 1<=n_pre) (PreH3: n_pre<=46340),
    problem_60_spec_z n_pre (n_pre*(n_pre+1) ÷ 2)`.
2. `proof_of_sum_to_n_return_wit_1` (was `Admitted.`): the SL entailment
   `TT && emp |-- "problem_60_spec_z n_pre (n_pre*(n_pre+1) ÷ 2)" && emp`
   (a disjunction of two identical branches).

`p060_sum_to_n_proof_auto.v` holds the five `safety_wit_*` overflow checks, each
`Admitted.` — this matches the normal QCP convention (verified against the
reference `QCP_demos_LLM/sum_proof_auto.v`, which also emits safety witnesses as
`Admitted.`). Per the verify rules, `proof_auto.v` is not edited.

## Core difficulty and resolution

After `unfold problem_60_spec_z, problem_60_spec`, obligation 1 reduces (in
`nat`) to:

    2 * Z.to_nat (n_pre*(n_pre+1) ÷ 2) = Z.to_nat n_pre * (Z.to_nat n_pre + 1)

i.e. the program returns `n*(n+1)/2` (Z arithmetic, no overflow thanks to
`n <= 46340`) and the spec states `2 * output = n*(n+1)` over `nat` via
`Z.to_nat`. Bridging the Z program value to the nat spec needed three facts:

1. **Exact division / evenness.** `n*(n+1)` is even, so
   `2 * (n*(n+1) ÷ 2) = n*(n+1)` in Z.
2. **Non-negativity.** `0 <= n_pre`, `0 <= n_pre+1`, `0 <= n_pre*(n_pre+1)`,
   `0 <= n_pre*(n_pre+1) ÷ 2` (so `Z.to_nat` is injective / `Z2Nat.id` applies).
3. **Nat/Z transport.** Lift the nat equality to Z via `Nat2Z.inj`,
   `Nat2Z.inj_mul`, `Nat2Z.inj_add`, then collapse `Z.of_nat (Z.to_nat x)` to `x`
   with `Z2Nat.id`.

### Tactics that did NOT work (recorded for reuse)

- `nia` / `lia` cannot close `Z.rem (n*(n+1)) 2 = 0` directly (nonlinear `mod`/
  `rem`), nor the `÷ 2` goals — `lia` reports "not a valid ring equation" when
  `÷` is present.
- `ring` fails when the same variable `n` occurs both as a polynomial variable
  (in `n+1`) and inside the `Z.quot` atom (`n ÷ 2`).

### Proof that worked

For evenness, `remember (n_pre ÷ 2) as q` to make the quotient a clean local
variable, decompose via `Z.quot_rem' : n = 2*(n÷2) + Z.rem n 2`, and case-split
on `Z.rem n 2 ∈ {0,1}` (`Z.rem_bound_pos`):

- `Z.rem n 2 = 0` ⇒ `n = 2*q` ⇒ `n*(n+1) = (q*(n+1))*2`, remainder 0 by
  `Z.rem_mul`.
- `Z.rem n 2 = 1` ⇒ `n = 2*q+1` ⇒ `n+1 = 2*(q+1)` ⇒ `n*(n+1) = (n*(q+1))*2`,
  remainder 0 by `Z.rem_mul`.

With `Z.rem (n*(n+1)) 2 = 0`, `Z.quot_rem'` gives
`n*(n+1) = 2*(n*(n+1)÷2) + 0`, hence `HZ : 2*(n*(n+1)÷2) = n*(n+1)`. The nat
goal is then transported to Z (`Nat2Z.inj` + `Nat2Z.inj_mul`/`inj_add` +
`!Z2Nat.id`) and closed with `HZ`.

Obligation 2 (`return_wit_1`) is discharged by `pre_process; entailer!` to
reduce the entailment to the pure proposition, then
`apply proof_of_sum_to_n_return_wit_1_split_goal_1; assumption` reuses
obligation 1.

## Final-check result

Dependency-ordered `coqc` sequence, all exit 0:

1. `deps/p060_sum_to_n.v` — OK
2. `p060_sum_to_n_goal.v` — OK
3. `p060_sum_to_n_proof_auto.v` — OK
4. `p060_sum_to_n_proof_manual.v` — OK (2 `Qed.`, no `Admitted`/`Abort`/`Axiom`)
5. `p060_sum_to_n_goal_check.v` — OK

## Reference examples / docs read (per verify skill §2)

- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — return-wit /
  `pre_process` / `entailer!` / `split_pure_spatial` patterns.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/div_test_proof_manual.v` —
  `÷` handled with `lia`/`nia` after case splits.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/Always_pos_proof_manual.v`
  and `Apos_lib.v` — `Z.quot_le_lower_bound` / `Z.quot_lt_upper_bound` usage.
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_auto.v` — confirmed safety
  witnesses are normally emitted as `Admitted.`.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/Always_pos_goal.v` — VC
  / `split_goal` structure.
- Coq stdlib (read-only, for lemma signatures only): `ZArith/Zquot.v`,
  `ZArith/Znat.v` (`Nat2Z`, `Z2Nat`), `ZArith/BinInt.v`,
  `Numbers/Integer/Abstract/ZDivTrunc.v` (`Z.rem_mul`, `Z.mul_rem`,
  `Z.rem_bound_pos`, `Z.quot_rem'`, `Z.quot_exact`, `Z.quot_pos`).

## Boundary compliance

- Edited only `p060_sum_to_n_proof_manual.v` (active QCP Coq dir).
- Did not edit `*_goal.v`, `*_proof_auto.v`, `*_goal_check.v`, the annotated C,
  the function contract, or `deps/`.
- No re-run of symexec after the proof-only edit (annotation unchanged).
- Probe / backup files kept only in the Coq dir `.tmp/` (cleaned at the end);
  `logs/` contains only `issues.md` and `metrics.md`.

Final Result: Success
