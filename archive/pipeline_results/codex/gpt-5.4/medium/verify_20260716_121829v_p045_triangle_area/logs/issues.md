# Issues

- Proof-only staging blocker: `SeparationLogic/examples/CAV/verify_20260716_121829v_p045_triangle_area/` currently contains only `run_audit.sh`, `logs/`, and an empty `deps/` directory. The expected staged files `p045_triangle_area_goal.v`, `p045_triangle_area_proof_auto.v`, `p045_triangle_area_proof_manual.v`, and `p045_triangle_area_goal_check.v` are absent.
- The runner prompt explicitly requires proof-only mode and also forbids rerunning `symexec`. With no staged VC artifacts or `last/` snapshot available in the active Coq directory, there is no allowed proof target to edit or compile.
- This is not a `contract_program_mismatch_blocker`. It is a workspace staging mismatch between the proof-only precondition and the actual files present in the active QCP mirror.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_121829v_p045_triangle_area/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_121829v_p045_triangle_area/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_121829v_p045_triangle_area/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_121829v_p045_triangle_area/logs/agent_last_message_20260716_122255.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
