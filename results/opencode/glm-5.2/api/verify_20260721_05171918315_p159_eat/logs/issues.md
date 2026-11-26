# Issues Log — p159_eat

## Case
- Input C: `p159_eat.c` (function `p159_eat`)
- Workspace: `verify_20260721_05171918315_p159_eat`
- Proof type: direct proof

## Annotation / Spec
- The staged C already contained complete annotations: function-level `Require`/`Ensure` using `problem_159_pre` and `problem_159_spec` from the read-only deps file `deps/p159_eat.v`.
- The spec is predicate-first (mathematical disjunction over `remaining >= need` vs `remaining < need`), not an algorithm mirror.
- No annotation changes were needed; symexec succeeded on the first run.

## Symexec
- `linux-binary/symexec` ran successfully on the first attempt, generating `p159_eat_goal.v`, `p159_eat_proof_auto.v`, `p159_eat_proof_manual.v`, `p159_eat_goal_check.v`.
- 5 manual VCs were generated in `p159_eat_proof_manual.v`:
  - `safety_wit_6` — overflow check for `number + remaining` (need > remaining branch)
  - `safety_wit_10` — overflow check for `number + need` (need <= remaining branch)
  - `safety_wit_12` — overflow check for `remaining - need` (need <= remaining branch)
  - `return_wit_1` — return spec for `need <= remaining` branch
  - `return_wit_2` — return spec for `need > remaining` branch

## Proof
- Safety witnesses (wit_6, 10, 12): pure arithmetic overflow checks. Proven by `split_pure_spatial` + `entailer!` (spatial weakening) + `unfold problem_159_pre; destruct; lia` (pure arithmetic from bounds `0 <= number,need,remaining <= 1000`).
- Return witnesses (wit_1, wit_2): existential instantiation of `output_l`, `output_size`, `data`. Spatial part required unfolding `IntArray.full` via `unfold IntArray.full, store_array, store_array_rec; simpl; entailer!` to match the pre's point-to facts with the goal's `IntArray.full` predicate. Pure part: `problem_159_spec` discharged by selecting the correct disjunct and using `lia` for the inequality.

## Key issue encountered
- `cancel` and bare `entailer!` could not directly match the goal's `IntArray.full retval_2 2 [a;b]` against the pre's individual point-to facts `(retval_2 + 0*sizeof(INT)) |-> a ** (retval_2 + 1*sizeof(INT)) |-> b`. Resolved by explicitly unfolding `IntArray.full → store_array → store_array_rec` (a Fixpoint) and reducing with `simpl`, after which `entailer!` matched the unfolded point-to form.

## Reference examples used
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v` — safety/return witness structure
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v` — `split_pure_spatial` + `cancel` pattern
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v` — `IntArray.full` handling
- `SeparationLogic/SeparationLogic/ArrayLibCore.v` — `IntArray.full = store_array storeA x n l` definition
- `SeparationLogic/SeparationLogic/ArrayLib.v` — `storeA x lo a = (x + lo * sizeof(INT)) # Int |-> a`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md` — tactic reference

## Final state
- All 5 manual VCs proven with real proof work (no Admitted, no Axiom).
- Full dependency-ordered compile sequence passes: deps → goal → proof_auto → proof_manual → goal_check.
- `proof_manual.v` contains only witness theorem proofs; no helper lemmas or forbidden top-level definitions.
