## Issues

- `symexec` initially failed on `QCP_examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/verify_20260616_18273731854_p079_decimal_to_binary.c:62` with `Lack of assertions in some paths for the loop!`.
- Fixed by adding loop invariants and post-write asserts for the three loops in `p079_decimal_to_binary` while preserving the original executable C and function contracts.
- Formal `symexec` now reaches file end and refreshes:
  - `SeparationLogic/examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/p079_decimal_to_binary_goal.v`
  - `SeparationLogic/examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/p079_decimal_to_binary_proof_auto.v`
  - `SeparationLogic/examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/p079_decimal_to_binary_goal_check.v`
- Current blocker is environment staging, not annotation/proof:
  - `bash SeparationLogic/examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/run_audit.sh`
  - fails at the first dependency compile command because the active case deps directory is missing
  - expected path:
    - `SeparationLogic/examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/deps/string_bridge.v`
  - audit log excerpt:
    - `Cannot open examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/deps`
    - `Can't find file ./examples/CAV/verify_20260616_18273731854_p079_decimal_to_binary/deps/string_bridge.v`
- `p079_decimal_to_binary_proof_manual.v` remains empty. No manual proof was attempted because the runner-provided deps staging required for the QCP compile chain is absent in the active case directory.

- Reference files consulted:
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_human/chars.c`
  - `QCP_examples/LLM_bench/Engineering/string/memory.c`
  - `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
