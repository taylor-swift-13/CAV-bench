# Issues

- Read required repo-level CAV verify skill and QCP official workflow/docs.
- Related examples consulted: `QCP_examples/LLM_bench/Engineering/string/{strlen.c,strcpy.c,strcmp.c,memory.c}`, `QCP_examples/QCP_demos_LLM/{chars.c,kmp_rel.c}`, `SeparationLogic/examples/QCP_demos_LLM/kmp_rel_proof_manual.v`, `SeparationLogic/examples/QCP_demos_LLM/sll_insert_sort_proof_manual.v`.
- Annotation work: added loop invariants/assertions for `is_prime_len` and `p143_words_in_sentence`; symexec succeeds on the active annotated C.
- Coq status: deps, generated goal, proof_auto, and proof_manual compile progressed partially, but `goal_check.v` requires missing manual witnesses. Manual proof work started in `p143_words_in_sentence_proof_manual.v`; remaining proof obligations include arithmetic/list semantic obligations tying `prime_loop_state`, `prime_len_flag`, and word-prefix predicates to the generated VCs.
- No contract/program semantic mismatch was confirmed. The current failure is an unfinished proof burden, not a contract_program_mismatch_blocker.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260619_18053311112_p143_words_in_sentence/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260619_18053311112_p143_words_in_sentence/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260619_18053311112_p143_words_in_sentence/logs/agent_last_message_20260619_180534.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
