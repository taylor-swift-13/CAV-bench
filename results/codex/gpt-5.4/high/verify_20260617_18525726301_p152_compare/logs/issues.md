# p152_compare issues

Status: `contract_program_mismatch_blocker`

The blocking VC is `p152_compare_entail_wit_1`.

Evidence:

- After `pre_process`, `sep_apply_l_atomic (IntArray.undef_full_to_undef_seg ...)`, `rewrite (IntArray.seg_empty ...)`, and `split_pures`, the generated pure obligations include `game_pre <> 0` and `guess_pre <> 0`.
- The active contract does not provide either fact. It only provides:
  - `IntArray::full(game, game_size, game_l)`
  - `IntArray::full(guess, guess_size, guess_l)`
  - size equality / `problem_152_pre` / `compare_int_range`
- In the QCP array library, `IntArray.full` on an empty list collapses to `n = 0 && emp` (`full_empty`), so the zero-length case does not imply non-null inputs.
- The current memory predicates also do not make `0` an impossible address via the available pointer-validity lemmas, so the needed non-null facts are not derivable from the precondition.

Why this is a contract/program mismatch:

- The C program is valid for `game_size = guess_size = 0`; in that case the loop does not execute, so null input pointers are semantically acceptable.
- Strengthening the contract to require `game != 0` and `guess != 0` would reject those callers and change the contract rather than complete the current one.

Current audit state:

- Source integrity: pass
- Symexec: pass
- `deps/p152_compare.v`: pass
- `p152_compare_goal.v`: pass
- `p152_compare_proof_auto.v`: pass
- `p152_compare_proof_manual.v`: pass only with unresolved obligations left as `Axiom`
- `p152_compare_goal_check.v`: pass
- `run_audit.sh`: fail at the final obligation-marker check because `proof_manual.v` still contains `Axiom`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260617_18525726301_p152_compare/coq/generated/p152_compare_proof_manual.v`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_18525726301_p152_compare/logs/agent_last_message_20260617_185257.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
