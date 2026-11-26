# Issues

- Manual proof is not yet complete. `p012_longest_proof_manual.v` still has remaining open goals in `proof_of_longest_entail_wit_7` after the `problem_12_spec_some_z` witness construction and the final `CharPtrArray2.full_split_to_missing_i` handoff.
- The exact runner-style `coqc` command from `run_audit.sh` cannot resolve `SimpleC.EE.CAV.proof_20260629_23053515350_p012_longest.p012_longest_goal` for `p012_longest_proof_auto.v` / `p012_longest_proof_manual.v` unless an extra path mapping is added:
  `-R examples/CAV/proof_20260629_23053515350_p012_longest SimpleC.EE.CAV.proof_20260629_23053515350_p012_longest`
- This is not a confirmed `contract_program_mismatch_blocker`. The current blocker is unfinished Rocq proof work in the manual witness file.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260629_23053515350_p012_longest/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260629_23053515350_p012_longest/logs/agent_last_message_20260629_230535.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
