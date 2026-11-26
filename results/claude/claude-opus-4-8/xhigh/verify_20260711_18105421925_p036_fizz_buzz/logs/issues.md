# Issues — verify_20260711_18105421925_p036_fizz_buzz

Target function: `fizz_buzz` (count occurrences of digit 7 in integers < n divisible by 11 or 13).
Contract and loop annotations were already staged; Verify phase = symexec + manual VC proofs. No
Contract/program change was needed (no `contract_program_mismatch_blocker`).

## Case shape

- deps spec (`deps/p036_fizz_buzz.v`) is defined over `nat` and bridged to `Z`:
  - `fizzbuzz_upto : Z -> Z`, `count_digit7 : Z -> Z`, `problem_36_spec_z n r := Z.to_nat r = fizz_buzz_impl (Z.to_nat n)`.
  - deps already supplies every arithmetic lemma needed: `count_digit7_nonneg`, `count_digit7_le_self`,
    `count_digit7_step_hit`, `count_digit7_step_miss`, `fizzbuzz_upto_0`,
    `fizzbuzz_upto_step_div11/div13/nondiv`, `fizzbuzz_upto_le_square`.
- 13 manual VCs in `proof_manual.v`: safety_wit_10, safety_wit_23, entail_wit_1, entail_wit_2,
  entail_wit_3_1, entail_wit_3_2, entail_wit_4, entail_wit_5_1, entail_wit_5_2, entail_wit_6_1,
  entail_wit_6_2, entail_wit_6_3, return_wit_1. The `*_split_goal_*` lemmas are `Abort` scaffolds
  (not members of `Module Type VC_Correct`), left as `Abort`.

## Issue 1 — QCP `%` = `Z.rem`, `/` = `Z.quot`, but deps lemmas use `Z.modulo` / `Z.div`

- Symptom: the goal prints `q % 10` / `q ÷ 10` (i.e. `Z.rem` / `Z.quot`) while `count_digit7_step_hit`,
  `fizzbuzz_upto_step_div11`, etc. are stated with `q mod 10` (`Z.modulo`) and `q / 10` (`Z.div`).
- Resolution: bridge for nonnegative operands with stdlib lemmas
  `Z.rem_mod_nonneg : 0<=a -> 0<b -> Z.rem a b = a mod b` and
  `Z.quot_div_nonneg : 0<=a -> 0<b -> a ÷ b = a / b`.
  Per witness: `assert (q mod 10 = 7) by (rewrite <- Z.rem_mod_nonneg by lia; assumption)` and
  `assert (q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia); rewrite Hquot`. `assumption` matches
  the `q % 10 = 7`/`i % 11 = 0` hypotheses because `%` is literally `Z.rem` (notation), keeping the
  proofs robust to the differing `PreH` index numbering across the div11/div13 witness families.

## Issue 2 — disjunctive VC form `(orig) \/ (strategy-reduced)`

- Each entail/return/safety VC is `(...) \/ (...)`. For the pure `TT && emp |-- pure && emp` witnesses
  (entail_wit_1..6_3, return_wit_1) the RIGHT disjunct is the strategy-reduced form; proved with
  `right; intros; <facts>; entailer!`. For safety_wit_10/23 and return_wit_1 both disjuncts are
  identical, so `left` is used. This matches the framework convention that discharging either disjunct
  discharges the VC.

## Issue 3 — overflow boundary (n <= 46340)

- safety_wit_10/23 must show `count + 1 <= INT_MAX`. Bound: `count <= count + count_digit7 q <= i_2*(i_2+1)`
  (`count_digit7_nonneg` + the invariant), and `i_2*(i_2+1) <= 46340*46341 = 2147441940 < INT_MAX = 2147483647`.
  Established with `assert (0 <= count_digit7 q) by apply count_digit7_nonneg` and
  `assert (i_2*(i_2+1) <= 46340*46341) by nia`, then `entailer!; lia`. `INT_MAX`/`INT_MIN` are literal
  notations (`IntLib.v`), so lia handles them directly.

## Issue 4 — `count_digit7 0 = 0` and `problem_36_spec_z` unfold

- Inner-loop exit witnesses (entail_wit_6_1/6_2) use `q = 0` (from `q <= 0 && 0 <= q`) and
  `count_digit7 0 = 0` (by `vm_compute; reflexivity`) plus `fizzbuzz_upto_step_div11/div13` to conclude
  `count = fizzbuzz_upto (i+1)`.
- return_wit_1: with `i = n_pre`, `rewrite PreH4; unfold problem_36_spec_z, problem_36_spec, fizzbuzz_upto;
  rewrite Nat2Z.id; reflexivity` discharges `Z.to_nat count = fizz_buzz_impl (Z.to_nat n_pre)`.

## Verification result

- Dependency-ordered `coqc` sequence green: deps -> goal -> proof_auto -> proof_manual -> goal_check.
- symexec re-run leaves `proof_manual.v` byte-identical ("manual proof file not updated ... already exists");
  full chain recompiles green against the freshly regenerated goal/proof_auto/goal_check.
- `proof_manual.v`: no `Admitted`, no `Axiom` declaration, no forbidden lemma (scanned all 23 names).
- Annotated C and contract preserved unchanged; proof_auto.v left as QCP-generated output (not edited).

Example paths consulted: deps `deps/p036_fizz_buzz.v` (all arithmetic lemmas); reference pattern from
prior CAV nat/Z number-theory case `p031_is_prime` (Z.rem↔nat-mod bridge, identical-disjunct/RIGHT-disjunct
convention, per-witness inline `assert`s since deps is read-only).
