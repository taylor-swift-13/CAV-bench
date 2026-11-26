## Issues

- Initial audit failed in `symexec` at `strlen(text)` because the call site did not instantiate the callee contract. Fixed by adding `/*@ where l = l, n = len */` on the `strlen` call in `verify_20260615_14552017930_p051_remove_vowels.c`.
- Next `symexec` failure was `Lack of assertions in some paths for the loop`. Fixed by adding a loop invariant for the `for` loop.
- The first proof attempt exposed that the invariant was too weak for downstream VC: generated `return_wit` / non-vowel branch goals were missing `char_range(l)` and the input nonzero fact. Fixed by strengthening the loop invariant with:
  - `char_range(l)`
  - `forall (k: Z), (0 <= k && k < len) => Znth(k, l, 0) != 0`
- Audit then failed during deps compilation because bare `Require Import string_bridge` matched stale `.vo` files from other CAV workspaces. Current case-local workaround: `run_audit.sh` now deletes conflicting `SeparationLogic/examples/CAV/*/deps/string_bridge.vo` and `.glob` before the official compile chain.
- Current remaining blocker is manual proof completion:
  - `goal_check` currently reports missing `proof_of_p051_remove_vowels_entail_wit_2_1`.
  - `proof_manual.v` already contains a working proof of `proof_of_p051_remove_vowels_entail_wit_1`.
  - While proving `entail_wit_2_1`, the current script is stuck at rewriting the prefix step from `remove_vowels_prefix i l` to `remove_vowels_prefix (i + 1) l` via `sublist_split` / `sublist_single`.

## References Read

- `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strcpy_proof_manual.v`
- `QCP_examples/QCP_demos_human/kmp_rel.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260615_14552017930_p051_remove_vowels/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_14552017930_p051_remove_vowels/logs/agent_last_message_20260615_145520.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
