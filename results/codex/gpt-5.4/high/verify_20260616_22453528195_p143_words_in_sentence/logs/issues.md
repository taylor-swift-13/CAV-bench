## Issues

- Symexec initially failed in `is_prime_len` because the `for (j = 2; j < len; j++)` loop had no invariant. Fixed by adding a predicate-first invariant over `prime_loop_state(len@pre, j, composite)`.
- After that, symexec failed at `strlen(sentence)` because the ghost arguments for `strlen` were not instantiated. Fixed by adding `/*@ where l = l, n = len*/` on the call.
- Symexec then exposed missing loop assertions and local-resource cleanup issues in `p143_words_in_sentence`. Fixed by adding loop invariants for the outer scan, space-skip loop, word-scan loop, copy loop, plus a block-exit `Assert` that summarizes back to the outer scan state.
- Current status: `linux-binary/symexec ...` reaches the end of both `is_prime_len` and `p143_words_in_sentence`, and generated `goal/proof_auto/goal_check` files are present. `p143_words_in_sentence_proof_manual.v` remains empty.
- Current blocker is not a VC/proof obligation. `bash SeparationLogic/examples/CAV/verify_20260616_22453528195_p143_words_in_sentence/run_audit.sh` fails at the first `coqc` step because the active staged deps directory is missing:
  - missing path: `SeparationLogic/examples/CAV/verify_20260616_22453528195_p143_words_in_sentence/deps/string_bridge.v`
  - missing path: `SeparationLogic/examples/CAV/verify_20260616_22453528195_p143_words_in_sentence/deps/p143_words_in_sentence.v`
  - audit log excerpt:
    - `Cannot open examples/CAV/verify_20260616_22453528195_p143_words_in_sentence/deps`
    - `Can't find file ./examples/CAV/verify_20260616_22453528195_p143_words_in_sentence/deps/string_bridge.v`
- The repository does contain read-only reference copies under ground-truth examples, e.g.:
  - `SeparationLogic/examples/CAV/ground_truth_p143_words_in_sentence/string_bridge.v`
  - `SeparationLogic/examples/CAV/ground_truth_p143_words_in_sentence/p143_words_in_sentence.v`
- I did not copy those files into the active case because the runner prompt explicitly forbids writing staged bare spec deps in the active `deps/` directory.

## Example Paths Read

- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `QCP_examples/LLM_bench/Engineering/string/search.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_22453528195_p143_words_in_sentence/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_22453528195_p143_words_in_sentence/logs/agent_last_message_20260616_224535.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
