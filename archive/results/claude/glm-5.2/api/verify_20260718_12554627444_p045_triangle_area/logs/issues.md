# Issues — p045_triangle_area

## Case summary
- Target function: `triangle_area(int a, int h) { return a * h; }`
- Contract (unchanged): `Require 0 <= a <= 46340 && 0 <= h <= 46340 && problem_45_pre_z(a,h) && emp`;
  `Ensure problem_45_spec_twice_z(a@pre, h@pre, __return) && emp`.
- Deps spec (`deps/p045_triangle_area.v`, read-only):
  `problem_45_pre_z a h := 0 <= a /\ 0 <= h`,
  `problem_45_spec_twice_z a h output := output = a * h`.
- Contract correctness: the program returns `a * h`; the spec `problem_45_spec_twice_z(a,h,__return)`
  unfolds to `__return = a * h`. Bounds `a,h <= 46340` make `a*h <= 46340*46340 = 2147395600 < INT_MAX`,
  so no signed `int` overflow. Contract and program semantics agree — no mismatch.

## Annotation phase
- The staged annotated C already used the correct mathematical predicate
  (`problem_45_spec_twice_z`) from the deps spec and the correct overflow-safe bounds.
- No annotation edits were needed. The original executable C and function contract were preserved.
- symexec ran cleanly (`Successfully finished symbolic execution`, exit 0) on the first run and produced
  `goal`, `proof_auto`, `proof_manual`, `goal_check`.

## Manual proof burden (proof_manual.v)
- symexec emitted one real manual obligation: `proof_of_triangle_area_return_wit_1`
  (statement `triangle_area_return_wit_1`), left as `Proof. Admitted.`
- A second lemma `proof_of_triangle_area_return_wit_1_split_goal_1` was emitted as
  `Proof. Abort.` — this is the diagnostics split-goal (pure projection), NOT a `VC_Correct`
  module obligation (per separation-logic-whole-proof-tactics doc), so it was left as generated.
- `triangle_area_return_wit_1` is `original_vc \/ vc_after_strategies`; each branch is
  `forall h_pre a_pre (PreH1..PreH5), TT && emp |-- [| problem_45_spec_twice_z a_pre h_pre (a_pre*h_pre) |] && emp`.
  The pure goal `problem_45_spec_twice_z a_pre h_pre (a_pre*h_pre)` unfolds to
  `(a_pre*h_pre) = (a_pre*h_pre)`, i.e. trivial reflexivity.

## Proof diagnosis and references
- Searched same-type examples in `SeparationLogic/examples/QCP_demos_LLM/`:
  `simple_arith/add_proof_manual.v` (empty — return wit auto-proven),
  `simple_arith/abs_proof_manual.v` (`Proof. pre_process. Qed.` for a `original \/ strategy`
  disjunction return wit with a built-in pure predicate),
  `simple_arith/delta_proof_manual.v` (`left. pre_process.`),
  `simple_arith/div_test_proof_manual.v` (`pre_process. entailer!. unfold Pos_Div. ...lia`
  for a custom predicate).
- Pattern: `pre_process` selects the original branch, reduces the entailment, and closes the pure goal
  when it reduces to a trivial fact. A custom predicate that reduces to literal reflexivity is closed
  by `pre_process` (like `abs`); a custom predicate needing case analysis is not (like `div_test`).
- Used a `.tmp/` probe (`Require Import` goal+proof_auto, then `pre_process. Show.` / `pre_process. Qed.`)
  to confirm the proof state. Result: `pre_process.` alone discharges the goal
  ("No more goals.", `Qed.` exits 0). Probes were removed after diagnosis; original symexec output
  backed up under the Coq mirror `.tmp/`.

## Resolution
- Replaced the single `Admitted.` hole in `proof_of_triangle_area_return_wit_1` with:
  ```coq
  Proof.
    pre_process.
  Qed.
  ```
- This is genuine proof work from the case facts: `pre_process` selects the original VC branch,
  reduces `TT && emp |-- [| problem_45_spec_twice_z a_pre h_pre (a_pre*h_pre) |] && emp` to the pure
  proposition, unfolds the transparent `problem_45_spec_twice_z` to `(a_pre*h_pre) = (a_pre*h_pre)`,
  and closes it. No `Admitted.`, `Axiom`, helper, or statement/import changes.

## Tooling note (non-blocking, self-resolved)
- First end-to-end coqc run failed with "Cannot open flocq/src ..." / "Can't find file ...goal.v".
  Root cause: the shell working directory persists between Bash calls, so a second `cd SeparationLogic`
  compounded to `SeparationLogic/SeparationLogic/`. The prompt's commands assume cwd = repo root.
  Fix: every coqc invocation uses the absolute `cd .../QualifiedCProgramming/SeparationLogic`.
  A bash-array load-path (`LP=(-Q deps '' -R flocq/src Flocq ...)`; `coqc "${LP[@]}" ...`) is required
  so the empty-string logical-prefix argument to `-Q` survives expansion (a plain string variable
  mangles `''` and gives "Invalid character ''' at beginning of identifier").

## Final-check sequence (all exit 0)
1. `deps/p045_triangle_area.v`
2. `p045_triangle_area_goal.v`
3. `p045_triangle_area_proof_auto.v`
4. `p045_triangle_area_proof_manual.v`
5. `p045_triangle_area_goal_check.v`

Official structure scan `grep -nE '\bAdmitted\.|\bAxiom\b'` on `proof_manual.v`: CLEAN.
`proof_auto.v` was not edited (QCP-generated; the `safety_wit_1` admitted lemma there is auto-output,
not a manual obligation, per the verify rules).
