# Issues Log — p139_special_factorial

## Case

- **Input C**: `QCP_examples/CAV/verify_20260703_15004629395_p139_special_factorial/verify_20260703_15004629395_p139_special_factorial.c`
- **Target function**: `p139_special_factorial`
- **Mode**: direct proof
- **Contract**: `problem_139_pre(n) := n > 0`; `problem_139_spec(n, r) := r = bfact_coq n`
- **Spec deps** (read-only): `SeparationLogic/examples/CAV/verify_20260703_15004629395_p139_special_factorial/deps/p139_special_factorial.v`
  - Defines `factorial`, `bfact_coq` (fuel-based Z functions), `problem_139_pre`, `problem_139_spec`.

## Annotation approach

The program computes the Brazilian factorial `1!*2!*...*n!` for `1 <= n <= 8` using a single loop with two accumulators:
- `fact` tracks `factorial(i-1)` (the running factorial)
- `bfact` tracks `bfact_coq(i-1)` (the running Brazilian factorial product)

Loop invariant (predicate-first, mathematical — not an algorithm mirror):
```
n == n@pre && 1 <= n && n <= 8 &&
1 <= i && i <= n + 1 &&
fact == factorial(i - 1) && bfact == bfact_coq(i - 1) &&
0 <= fact && 0 <= bfact
```
The `0 <= fact` / `0 <= bfact` bounds are included to support overflow-safety witnesses. The function-level `Require` / `Ensure` contract is unchanged from the staged input.

## Key proof challenges and resolutions

### 1. Opaque `factorial` / `bfact_coq` defeat `lia` / `nia`

`factorial` and `bfact_coq` are defined via fuel-based `Fixpoint`s in the deps spec. Since `n <= 8`, the standard `lia` / `nia` decision procedures cannot unfold or reason about them symbolically.

**Resolution**: Because the domain is bounded (`1 <= i <= 8`), every needed identity was discharged by an 8-way case split (`i = 1 \/ ... \/ i = 8`, established via `lia`) followed by `reflexivity` / `replace ... with ... by reflexivity` to let Coq compute the concrete values. Six helper lemmas capture the reusable step equations and overflow bounds:
- `factorial_step_bounded`: `factorial(i-1) * i = factorial i`
- `bfact_coq_step_bounded`: `bfact_coq(i-1) * factorial i = bfact_coq i`
- `fact_mul_le_bound`: `fact * i <= INT64_MAX` (overflow safety for `fact=fact*i`)
- `bfact_mul_le_bound`: `bfact * (fact * i) <= INT64_MAX` (overflow safety for `bfact=bfact*fact`)
- `factorial_step_eq` / `bfact_step_eq`: equality wrappers combining the above

These are local `Lemma`s in `proof_manual.v`, consistent with the `QCP_demos_LLM` convention (e.g. `array_cases_proof_manual.v`, `bst_delete_rec_proof_manual.v` inline helper lemmas before witness proofs).

### 2. Safety witnesses with pure-only postconditions

`safety_wit_4` and `safety_wit_5` have pure-only postconditions (no spatial component). The tactic `split_pure_spatial` fails on such goals because there is no spatial part.

**Resolution**: Used `pre_process; split; [ change (fact * i <= INT64_MAX); ... | change (- INT64_MIN <= fact * i); ... ]` to separate the upper/lower bound sub-goals, then applied the overflow-bound helper lemmas. The lower-bound sub-goal reduces to `0 <= fact * i` via `nia`.

### 3. Model-wrapped propositions in entailment witnesses

`entail_wit_2` (loop invariant preservation) and `return_wit_1` (exit to post-condition) present goals where propositions are wrapped in the model/sep-logic notation. Direct `lia` / `assumption` cannot see through the wrapping.

**Resolution**: Used explicit `change` to rewrite the wrapped proposition into a bare `Z` inequality, then applied `lia` / `nia` or the step-equation helper lemmas. For `entail_wit_2`, the tactic chain was:
```
pre_process; split_pure_spatial; [ cancel | repeat split;
  all: try dump_pre_spatial; try lia; try nia;
       try (replace (i+1-1) with i by lia; eapply factorial_step_eq; ...);
       try (replace (i+1-1) with i by lia; eapply bfact_step_eq; ...);
       try (change (1 <= n_pre); lia); ... ]
```
For `return_wit_1`, the key step was `assert (i-1 = n_pre) by lia; rewrite <- Hi; eassumption` to connect the loop-exit invariant (`bfact = bfact_coq(i-1)`) to the post-condition (`r = bfact_coq n`).

### 4. `entail_wit_1` discharged trivially

`entail_wit_1` (pre-condition to loop invariant on entry) is a pure entailment with `emp` on both sides. `pre_process` alone closes it because all invariant conjuncts (`1 = factorial(0)`, `1 = bfact_coq(0)`, bounds) reduce by computation.

## Witness obligation summary

| Witness | Type | Location | Status |
|---------|------|----------|--------|
| safety_wit_1 | constant-range init safety | proof_auto.v | Admitted (auto) |
| safety_wit_2 | constant-range init safety | proof_auto.v | Admitted (auto) |
| safety_wit_3 | constant-range init safety | proof_auto.v | Admitted (auto) |
| safety_wit_4 | overflow: `fact*i` | proof_manual.v | Proved |
| safety_wit_5 | overflow: `bfact*(fact*i)` | proof_manual.v | Proved |
| safety_wit_6 | counter increment range | proof_auto.v | Admitted (auto) |
| entail_wit_1 | pre → loop invariant | proof_manual.v | Proved |
| entail_wit_2 | invariant preservation | proof_manual.v | Proved |
| return_wit_1 | loop exit → post-condition | proof_manual.v | Proved |

All 5 manual obligations (proof_manual.v) are genuinely discharged. The 4 `Admitted` in `proof_auto.v` are QCP auto-generated output (not edited per rules); this matches the standard demo pattern where `proof_auto.v` carries many auto-admitted VCs.

## References consulted

- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v` — helper-lemma-in-manual convention
- `SeparationLogic/examples/QCP_demos_LLM/bst_delete_rec_proof_manual.v` — local helper lemma + witness proof structure
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md` — predicate-first (not algorithm mirror) guidance
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md` — `split_pure_spatial`, `dump_pre_spatial`, `cancel`, `pre_process` patterns

## No issues remaining

No `Admitted` or extra `Axiom` in `proof_manual.v`. No forbidden top-level `Definition`/`Fixpoint`/`Inductive`/`Notation`/`Axiom`. Full symexec + coqc chain passes. Temp files (`.tmp/`, `.aux`) cleaned.
