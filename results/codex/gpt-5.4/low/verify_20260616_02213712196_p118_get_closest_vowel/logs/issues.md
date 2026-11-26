## Issue Log

- Symexec initially failed at `strlen(word)` because the call lacked a `where` instantiation for the callee `With l n` contract. Fixed by changing the call to `strlen(word) /*@ where l = l, n = len */`.
- Symexec then failed at the main loop with `Lack of assertions in some paths for the loop!`. Fixed by adding a loop invariant carrying:
  - bounds for `i`
  - preserved input string resource
  - the right-to-left hidden property `no_candidate_after(i, l)`
  - live local value-range facts for `cur/right/left` and the three vowel flags
- After the annotation fixes, `linux-binary/symexec ...` succeeded and generated:
  - `p118_get_closest_vowel_goal.v`
  - `p118_get_closest_vowel_proof_auto.v`
  - `p118_get_closest_vowel_goal_check.v`
  - empty `p118_get_closest_vowel_proof_manual.v`
- The required audit then failed during the staged bare-spec dependency compile:

```text
File "./examples/CAV/verify_20260616_02213712196_p118_get_closest_vowel/deps/p118_get_closest_vowel.v", line 49, characters 0-29:
Error: Required library string_bridge matches several files in path
```

- Concrete conflicting artifacts reported by `coqc`:
  - `SeparationLogic/examples/CAV/verify_20260616_02053422620_p079_decimal_to_binary/deps/string_bridge.vo`
  - `SeparationLogic/examples/CAV/verify_20260616_02213712196_p118_get_closest_vowel/deps/string_bridge.vo`

- This is an environment/build-artifact collision, not a contract/program semantic mismatch. The current sandbox policy blocked removal of the unrelated external `.vo/.glob/.aux` artifact, so the dependency-ordered audit cannot be completed from within the allowed write surface.

- Reference examples consulted:
  - `QCP_examples/CAV/verify_20260615_21435916539_p078_hex_key/verify_20260615_21435916539_p078_hex_key.c`
  - `QCP_examples/CAV/verify_20260615_1510589435_p054_same_chars/verify_20260615_1510589435_p054_same_chars.c`
  - `QCP_examples/CAV/verify_20260615_14220114322_p154_cycpattern_check/verify_20260615_14220114322_p154_cycpattern_check.c`
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_02213712196_p118_get_closest_vowel/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_02213712196_p118_get_closest_vowel/logs/agent_last_message_20260616_022138.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
