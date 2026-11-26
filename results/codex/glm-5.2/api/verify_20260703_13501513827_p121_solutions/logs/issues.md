# Issues Log — p121_solutions

## Case
- Target function: `p121_solutions` (sum of odd elements at even positions)
- Verification mode: direct proof
- Annotated C: `QCP_examples/CAV/verify_20260703_13501513827_p121_solutions/verify_20260703_13501513827_p121_solutions.c`
- Coq dir: `SeparationLogic/examples/CAV/verify_20260703_13501513827_p121_solutions/`

## Annotation
Annotation was completed in a prior session. The C file uses predicate-first
style with the mathematical spec `sum_odd_at_even_upto(i, lv)` (defined in
`deps/p121_solutions.v`) as the loop invariant's logical state, avoiding any
algorithm mirror. Preconditions include `sum_odd_at_even_int_range(lv)` to
guarantee no integer overflow during summation.

## Symexec
Symexec succeeded, generating `p121_solutions_goal.v`, `p121_solutions_proof_auto.v`,
`p121_solutions_proof_manual.v`, and `p121_solutions_goal_check.v`.
Five manual proof obligations: `safety_wit_10`, `entail_wit_1`, `entail_wit_2_1`,
`entail_wit_2_2`, `return_wit_1`.

## Proof Issues Found and Fixed

### Issue 1: `rewrite H8 in Hstep` direction error (entail_wit_2_1, entail_wit_2_2)
- **Symptom**: `rewrite H8 in Hstep` failed with "Found no subterm matching 's' in Hstep."
- **Root cause**: `H8 : s = sum_odd_at_even_upto i lv` and `Hstep` (from
  `sum_odd_step`) contains `sum_odd_at_even_upto i lv` on the RHS, not `s`.
  `rewrite H8` replaces `s` → `sum_odd_at_even_upto i lv`, but `s` does not
  appear in `Hstep`.
- **Fix**: Changed to `rewrite <- H8 in Hstep` which replaces
  `sum_odd_at_even_upto i lv` → `s` in `Hstep`, aligning the step equation with
  the goal.
- **Affected**: lines 140 and 163 of `p121_solutions_proof_manual.v`.

### Issue 2: Missing `symmetry` in return_wit_1
- **Symptom**: `apply sum_odd_at_even_upto_beyond` failed to unify.
- **Root cause**: After `rewrite H7` (where `H7 : s = sum_odd_at_even_upto i lv`),
  the goal becomes `sum_odd_at_even_upto i lv = sum_odd_at_even_upto (Zlength lv) lv`,
  but `sum_odd_at_even_upto_beyond` concludes
  `sum_odd_at_even_upto (Zlength lv) lv = sum_odd_at_even_upto i lv` — the sides
  are swapped.
- **Fix**: Added `symmetry.` before `apply sum_odd_at_even_upto_beyond`.
- **Affected**: line 180 of `p121_solutions_proof_manual.v`.

## Helper Lemmas (in proof_manual.v)
1. `Znth_ge_length` — `Znth idx lv 0 = 0` when `idx >= Zlength lv`.
2. `sum_odd_nat_zero_tail` — zero-tail terms don't change the partial sum.
3. `sum_odd_at_even_upto_beyond` — when `i*2 >= Zlength lv`, the partial sum
   equals the full sum.
4. `sum_odd_step` — one-step unfolding of `sum_odd_at_even_upto (i+1)`.

## Final Check
Full QCP final-check sequence compiles cleanly:
deps → goal → proof_auto → proof_manual → goal_check.

No `Admitted`, no extra `Axiom`, no forbidden top-level
`Definition`/`Fixpoint`/`Inductive`/`Notation` in `proof_manual.v`.

## References Consulted
- `../skills/verify/SKILL.md` — CAV verify workflow and compile boundary.
- `.agents/skills/verification-orchestrator/SKILL.md` — phase and file boundary rules.
- `.agents/skills/final-check/SKILL.md` — final compile/check workflow.
- `.agents/skills/vc-proving/SKILL.md` — proof tactic guidance.
- QCP demos in `QCP_examples/QCP_demos_LLM/` and
  `SeparationLogic/examples/QCP_demos_LLM/` for separation-logic proof patterns.
