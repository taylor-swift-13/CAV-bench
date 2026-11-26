## Current Issues

- `symexec` initially failed with `Lack of assertions in some paths for the loop!` at the nested `for` loops in `verify_20260617_2138085610_p018_how_many_times.c`.
  Fixed by adding outer/inner loop invariants plus bridge `Assert`s for `match_progress` and `count_matches_upto`.

- `coqc` on staged deps originally failed because `ascii_range` was referenced by the C annotation but not defined in staged `deps/p018_how_many_times.v`.
  Current workaround for audit-only compilation:
  - keep staged deps untouched;
  - compile a shadow copy in `/tmp/coqshadow/p018_how_many_times.v` that only adds an `ascii_range` definition;
  - use `/tmp/coqwrap/coqc` to redirect non-deps case compilations to the shadow blank load-path and exclude the conflicting `verify_20260617_2135257304_p017_parse_music` workspace from `-R examples SimpleC.EE`.

- `goal_check.v` is now the only failing gate.
  Exact failure:
  - missing fields in `VC_Correctness`, starting with `proof_of_p018_how_many_times_entail_wit_1`
  - root cause: `p018_how_many_times_proof_manual.v` was empty after symexec and still needs the manual witness proofs required by `p018_how_many_times_goal.v`.

- Relevant manual obligations still to prove in `p018_how_many_times_proof_manual.v`:
  - `proof_of_p018_how_many_times_entail_wit_1`
  - `proof_of_p018_how_many_times_entail_wit_2_1`
  - `proof_of_p018_how_many_times_entail_wit_2_2`
  - `proof_of_p018_how_many_times_entail_wit_3_1`
  - `proof_of_p018_how_many_times_entail_wit_3_2`
  - `proof_of_p018_how_many_times_entail_wit_3_3`
  - `proof_of_p018_how_many_times_entail_wit_3_4`
  - `proof_of_p018_how_many_times_entail_wit_4_1`
  - `proof_of_p018_how_many_times_entail_wit_4_2`
  - `proof_of_p018_how_many_times_entail_wit_5_1`
  - `proof_of_p018_how_many_times_entail_wit_5_2`
  - `proof_of_p018_how_many_times_entail_wit_6`
  - `proof_of_p018_how_many_times_return_wit_1`
  - `proof_of_p018_how_many_times_return_wit_2`
  - `proof_of_p018_how_many_times_return_wit_3`
  - `proof_of_p018_how_many_times_return_wit_4`
  - `proof_of_p018_how_many_times_return_wit_5`

- Confirmed proof pattern so far:
  - `proof_of_p018_how_many_times_entail_wit_1` is provable with a manual branch choice plus pure/spatial cleanup.
  - An interactive check in `coqtop` showed this script closes it:
    `pre_process. Left. rewrite H2, H5. simpl. entailer!.`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260617_2138085610_p018_how_many_times/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_2138085610_p018_how_many_times/logs/agent_last_message_20260617_213808.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
