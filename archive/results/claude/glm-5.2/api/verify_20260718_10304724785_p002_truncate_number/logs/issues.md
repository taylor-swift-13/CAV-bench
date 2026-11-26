# issues.md — verify_20260718_10304724785_p002_truncate_number

## Case summary

Target function `truncate_number(numerator, denominator)` returns `numerator % denominator`.
Contract (unchanged) requires `0 <= numerator < INT_MAX`, `0 < denominator < INT_MAX`,
`problem_2_pre_z(numerator, denominator)` and ensures
`problem_2_spec_z(numerator@pre, denominator@pre, __return)`.

The staged bare spec (`deps/p002_truncate_number.v`) defines:

```
problem_2_pre_z n d := 0 <= n /\ 0 < d
problem_2_spec_z n d o := o = Z.modulo n d /\ 0 <= o < d
```

## Annotation / symexec

- Annotated C and contract were already correct and were not modified (original executable
  program and contract preserved).
- `symexec` ran cleanly from `QualifiedCProgramming/` with the canonical `-I`/`-slp` flags and
  generated `p002_truncate_number_goal.v`, `p002_truncate_number_proof_auto.v`,
  `p002_truncate_number_proof_manual.v`, `p002_truncate_number_goal_check.v`.
- `proof_auto.v` carries `proof_of_truncate_number_safety_wit_1` as `Admitted` (QCP-generated,
  not edited per skill rules; same pattern as `swap_proof_auto.v`). The safety VC is in fact
  trivially provable (`0 < denominator` gives `denominator <> 0` and `denominator <> -1`), but it
  lives in the auto file, so it was left untouched.

## Key proof issue: `Z.rem` vs `Z.modulo`

The C `%` operator is emitted by symexec as `Z.rem` (truncated remainder, sign of the dividend —
matches C semantics), via the `sac`-scope notation `x % y := Z.rem x y`. The spec, however, uses
`Z.modulo` (Euclidean). These differ in general, so the functional VC is NOT a trivial `reflexivity`.

Under the contract precondition `0 <= numerator` and `0 < denominator` the two coincide, so the
case is provable (not a `contract_program_mismatch_blocker`):

- `Z.rem_mod_nonneg : forall a b, 0 <= a -> 0 < b -> a % b = a mod b`
  (here `a % b` is `Z.rem`, `a mod b` is `Z.modulo`) gives `Z.rem n d = Z.modulo n d`.
- `Z.mod_pos_bound : forall a b, 0 < b -> 0 <= a mod b < b` gives the range `0 <= o < d`.

## Manual proof work (proof_manual.v)

Two obligations; both discharged with real proofs (no `Admitted`/`Abort`/`Axiom`/`admit`):

1. `proof_of_truncate_number_return_wit_1_split_goal_1` (was `Proof. Abort.` diagnostic):
   `unfold problem_2_spec_z`; `pose proof (Z.rem_mod_nonneg ...)`; `rewrite`; `split` into
   `reflexivity` and `apply Z.mod_pos_bound; assumption`.

2. `proof_of_truncate_number_return_wit_1` (was `Proof. Admitted.`):
   `pre_process` (picks a branch of the disjunction and intros `denominator_pre`,
   `numerator_pre`, `PreH1..PreH5`); `entailer!` cancels the spatial `emp |-- emp` and reduces the
   entailment to the pure goal `problem_2_spec_z numerator_pre denominator_pre (numerator_pre % denominator_pre)`;
   closed by `apply proof_of_truncate_number_return_wit_1_split_goal_1; assumption`.

Reference examples consulted: `SeparationLogic/examples/QCP_demos_LLM/swap_proof_manual.v`
(`pre_process`/`entailer!` return-wit pattern) and `swap_goal.v` (disjunctive `return_wit_1`
shape). `Locate`/`Search` in a `.tmp/` probe confirmed `x % y := Z.rem x y` and the two stdlib
lemmas.

## Final-check sequence (run from `SeparationLogic/`, dependency order, non-parallel)

| step | file | exit |
|------|------|------|
| deps | `deps/p002_truncate_number.v` | 0 |
| goal | `p002_truncate_number_goal.v` | 0 |
| proof_auto | `p002_truncate_number_proof_auto.v` | 0 |
| proof_manual | `p002_truncate_number_proof_manual.v` | 0 |
| goal_check | `p002_truncate_number_goal_check.v` | 0 |

All steps pass. No `contract_program_mismatch_blocker`: the spec matches the program semantics
under the stated precondition.
