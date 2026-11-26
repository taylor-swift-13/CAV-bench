# Issues — p041_car_race_collision

## Case summary
- Target function: `car_race_collision(int n)`, body `return n*n;`.
- Contract (preserved, not edited):
  - Require: `0 <= n && n * n <= INT_MAX && emp`
  - Ensure: `problem_41_spec_z(n@pre, __return) && emp`
- Spec (deps/p041_car_race_collision.v, read-only):
  `problem_41_spec_z n r := Z.to_nat r = Z.to_nat n * Z.to_nat n` (via `problem_41_spec` on nats).

## Generated VCs
symexec produced an empty `proof_auto.v`; both obligations landed in `proof_manual.v` as `Admitted`:
1. `car_race_collision_safety_wit_1` — no-overflow safety for `n*n`:
   `... |-- " n*n <= INT_MAX " && " INT_MIN <= n*n "`.
2. `car_race_collision_return_wit_1` — postcondition:
   `TT && emp |-- " problem_41_spec_z n_pre (n_pre*n_pre) " && emp`.
(The `*_split_goal_*` lemmas are QCP-generated scaffolding left as `Proof. Abort.`; they are
not part of `VC_Correct` and compile as-is.)

## Issue 1: safety_wit_1 — `split_pures` reported "No such goal"
- Symptom: proof `pre_process. split_pures. - dump_pre_spatial. lia. - dump_pre_spatial. nia.`
  failed at `split_pures` with `Error: No such goal.`
- Diagnosis: `pre_process` on this safety witness already discharges both conjuncts
  (`n*n <= INT_MAX` from PreH2; `INT_MIN <= n*n` from `0 <= n` via its built-in int
  automation), leaving zero goals — so `split_pures` had nothing to run on. This matches the
  recorded pattern "'No such goal' = pre_process already closed it".
- Fix: proof reduced to `Proof. pre_process. Qed.` (a genuine complete proof, not an axiom).

## Issue 2: return_wit_1 — nat/Z square identity
- Goal after `pre_process` + `entailer!`: `Z.to_nat (n_pre*n_pre) = Z.to_nat n_pre * Z.to_nat n_pre`.
- Fix: `unfold problem_41_spec_z, problem_41_spec.` then
  `rewrite Z2Nat.inj_mul by lia.` (side conditions `0 <= n_pre` from PreH1) then `reflexivity.`

## Reference examples consulted
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — safety_wit / split_pures / dump_pre_spatial idiom.
- `SeparationLogic/examples/QCP_demos_LLM/swap_proof_manual.v` — `pre_process. ... entailer!.` return-witness idiom.
- `SeparationLogic/examples/QCP_demos_LLM/bst_fp_delete_proof_manual.v` — `split_pure_spatial`/`split_pures`/`lia` on INT_MIN safety goals.
- `SeparationLogic/IntLib.v` — `Notation "'INT_MIN'" := (-2147483648)`.

## symexec re-run note
Re-running symexec regenerates `goal.v`/`proof_auto.v`/`goal_check.v` but preserves an existing
`proof_manual.v` ("manual proof file not updated ... file already exists"), so manual proofs are safe.

## Final compile
Dependency-ordered `coqc` sequence (deps → goal → proof_auto → proof_manual → goal_check) all OK.
No `Admitted`, no added `Axiom`, no forbidden lemmas in `proof_manual.v`.
