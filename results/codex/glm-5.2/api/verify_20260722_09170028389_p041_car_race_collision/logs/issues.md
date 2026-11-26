# Issues Log — p041_car_race_collision

## Case Summary

Function `car_race_collision(int n)` returns `n*n`. The spec `problem_41_spec_z(n, r)`
unfolds to `Z.to_nat r = Z.to_nat n * Z.to_nat n` (nat multiplication). The annotation
was already correct in the staged C file — no annotation changes were needed.

## Symexec

Symexec ran successfully on the first attempt, generating 5 manual VC obligations:
- `safety_wit_1_split_goal_1`: `n*n <= INT_MAX` (direct from hypothesis)
- `safety_wit_1_split_goal_2`: `INT_MIN <= n*n` (from `0 <= n`)
- `safety_wit_1`: combined safety witness (disjunction of two identical branches)
- `return_wit_1_split_goal_1`: `problem_41_spec_z n (n*n)` (pure, no spatial post)
- `return_wit_1`: combined return witness (disjunction; post-condition is `"Q" && emp`)

## Proof Attempts

### Attempt 1 — `pre_process` on all goals
Used `pre_process` followed by `dump_pre_spatial`. Failed: `pre_process` includes
`try (solve [entailer!])` which auto-solved the safety split goals, leaving no goal
for `dump_pre_spatial`. Error: `No such goal`.

### Attempt 2 — `intros` + `split_pure_spatial` on return split goal
Switched to `intros`-based approach. Applied `split_pure_spatial` to the return
**split** goal, but the split goal's post-condition is just `"Q"` (no `&& emp`),
so `split_pure_spatial` failed: `RHS must be (pure && spatial) or (spatial && pure)`.

### Attempt 3 — Correct tactic selection (final)
- Safety goals: `intros` → `dump_pre_spatial` → `assumption`/`lia`
- Safety combined: `left` → `intros` → `split_pures` → `dump_pre_spatial` per subgoal
- Return split goal: `intros` → `dump_pre_spatial` → `unfold` → `exact (Z2Nat.inj_mul ...)`
- Return combined: `left` → `intros` → `split_pure_spatial` → `entailer!` (spatial) then `dump_pre_spatial` + `exact (Z2Nat.inj_mul ...)` (pure)

Key insight: `split_pure_and_spatial_goals` produces the **spatial** subgoal first,
then the **pure** subgoal (from the lemma `P |-- spatial -> P |-- pure -> P |-- pure && spatial`).

## Final State

All 5 manual VCs proved with `Qed`. No `Admitted`, no `Axiom`, no forbidden lemmas,
no top-level definitions in `proof_manual.v`. Full compilation sequence passes.
