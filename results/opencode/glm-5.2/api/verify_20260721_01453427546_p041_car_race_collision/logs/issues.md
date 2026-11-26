# Issues Log — p041_car_race_collision

## Case
- **Input C**: `QCP_examples/CAV/verify_20260721_01453427546_p041_car_race_collision/verify_20260721_01453427546_p041_car_race_collision.c`
- **Target function**: `car_race_collision(int n)` — returns `n*n`
- **Spec** (deps `p041_car_race_collision.v`): `problem_41_spec_z n r := Z.to_nat r = Z.to_nat n * Z.to_nat n` (via `problem_41_spec`)
- **Contract**: `Require 0 <= n && n*n <= INT_MAX && emp`; `Ensure problem_41_spec_z(n@pre, __return) && emp`

## Phase: symexec
- Ran symexec with the exact runner-provided command. Symexec succeeded on first run, generating `p041_car_race_collision_goal.v`, `p041_car_race_collision_proof_auto.v`, `p041_car_race_collision_proof_manual.v`, `p041_car_race_collision_goal_check.v`.
- The C file uses `#include "../../verification_stdlib.h"`. The LSP flagged this as not found (recommending bare `verification_stdlib.h`), but **symexec resolved it successfully** via the `-IQCP_examples/QCP_demos_LLM/` include path. Since the runner prompt requires preserving the original program and symexec succeeded, no change was made to the include.

## Phase: proof (proof_manual.v)
- The generated `proof_manual.v` had 5 manual obligations: 2 `Abort` (split goals for safety), 2 `Admitted` (main safety + return witnesses), 1 `Abort` (split goal for return).
- **VCs**:
  1. `safety_wit_1_split_goal_1`: `&( "n" ) # Int |-> n_pre |-- "n_pre*n_pre <= INT_MAX"` — directly from `PreH2`.
  2. `safety_wit_1_split_goal_2`: `&( "n" ) # Int |-> n_pre |-- "INT_MIN <= n_pre*n_pre"` — from `0 <= n_pre` (PreH1), so `0 <= n*n`, and `INT_MIN <= 0`.
  3. `safety_wit_1`: disjunction `(P \/ P)` with both branches identical — `pre_process` auto-splits.
  4. `return_wit_1_split_goal_1`: `TT && emp |-- "problem_41_spec_z n_pre (n_pre*n_pre)"` — unfold spec, use `Z2Nat.inj_mul` (since `0 <= n_pre` implies `0 <= n*n`).
  5. `return_wit_1`: disjunction `(P \/ P)` — `pre_process` auto-splits.

- **First attempt**: Used `pre_process. entailer!.` for split_goal_1, but `pre_process` already closed the goal, causing `entailer!` to fail with "No such goal."
- **Fix**: Changed to `pre_process; try entailer!; try lia.` for safety witnesses (handles both cases where `pre_process` fully closes or leaves arithmetic goals). For return witnesses, used `pre_process; try entailer!.` followed by `unfold problem_41_spec_z, problem_41_spec` + `Z2Nat.inj_mul` rewrite.
- **Result**: All 5 lemmas compiled successfully. No `Admitted`, no `Abort`, no extra `Axiom`.

## Phase: final-check (coqc compilation)
- Compiled in dependency order: `deps/p041_car_race_collision.v` → `p041_car_race_collision_goal.v` → `p041_car_race_collision_proof_auto.v` → `p041_car_race_collision_proof_manual.v` → `p041_car_race_collision_goal_check.v`.
- All 5 files compiled with exit code 0, no errors.

## Forbidden lemma scan
- Scanned `p041_car_race_collision_proof_manual.v` against the forbidden lemma list (23 lemmas). No matches found.
- Tactics used: `pre_process`, `entailer!`, `lia`, `nia`, `Z2Nat.inj_mul`, `unfold`, `assert`, `rewrite`, `reflexivity` — none are forbidden.

## Admitted / Axiom review
- `proof_manual.v`: No `Admitted`, no `Abort`, no extra `Axiom` (only `Axioms` module import from AUXLib).
- `goal.v`: Contains `Axiom proof_of_...` in `Module Type VC_Correct` — this is the generated abstract signature, not a manual proof hole. Tool-generated, not hand-modified.

## Conclusion
All manual proof obligations discharged with real proofs. Full compilation chain passes. No contract/program mismatch.
