## Issue 1: initial symexec failed on missing loop assertions

- symptom:
  `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260705_0105136413_p079_decimal_to_binary/verify_20260705_0105136413_p079_decimal_to_binary.c --no-exec-info`
  failed with:
  `fatal error: Error: Lack of assertions in some paths for the loop!`
  at `QCP_examples/CAV/verify_20260705_0105136413_p079_decimal_to_binary/verify_20260705_0105136413_p079_decimal_to_binary.c:63:8`
- cause:
  the staged C file had function-level contract only; all three loops were missing `Inv Assert`, and the zero / return bridges for the char buffer were also absent.
- fix:
  added predicate-first loop invariants and bridging `Assert` blocks in the active annotated C:
  - counting loop uses `binary_count_state`
  - zero-fill loop uses `CharArray::full(...repeat_Z(0, i)) * CharArray::undef_seg(...)`
  - final fill loop uses `decimal_binary_full_state`
  - zero branch and final return now bridge to the function postcondition shape
- result:
  symexec now reaches file tail and regenerates the case target `.v` files.

## Issue 2: manual proof skeleton was not generated because `proof_manual.v` already existed as an empty file

- symptom:
  symexec reported:
  `Warning: manual proof file not updated. file open failed or file already exists.`
- cause:
  `SeparationLogic/examples/CAV/verify_20260705_0105136413_p079_decimal_to_binary/p079_decimal_to_binary_proof_manual.v`
  existed but had size `0`.
- fix:
  backed up the generated target `.v` files into the case `.tmp/`, moved the empty `proof_manual.v` aside inside `.tmp/`, and reran symexec.
- result:
  the formal manual skeleton was generated. Current manual burden is:
  - `p079_decimal_to_binary_safety_wit_21`
  - `p079_decimal_to_binary_entail_wit_1`
  - `p079_decimal_to_binary_entail_wit_2`
  - `p079_decimal_to_binary_entail_wit_3`
  - `p079_decimal_to_binary_return_wit_1`

## Issue 3: read-only staged deps are incomplete, so runner-side dependency compilation is blocked

- symptom:
  runner-specified deps compilation failed on:
  `cd SeparationLogic && coqc -Q examples/CAV/verify_20260705_0105136413_p079_decimal_to_binary/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/verify_20260705_0105136413_p079_decimal_to_binary/deps/p079_decimal_to_binary.v`
  with:
  `Error: Cannot find a physical path bound to logical path base_conversion_lib.`
- cause:
  the read-only staged file
  `SeparationLogic/examples/CAV/verify_20260705_0105136413_p079_decimal_to_binary/deps/p079_decimal_to_binary.v`
  contains:
  `Require Export base_conversion_lib binary_digits_lib.`
  but the active read-only deps directory only contains:
  - `string_bridge.v`
  - `p079_decimal_to_binary.v`
  and no staged bare modules named `base_conversion_lib.v` or `binary_digits_lib.v`.
- checks performed:
  - searched allowed `QCP_examples/`, `SeparationLogic/examples/`, and `tutorial/` scopes; no `base_conversion_lib.v` or `binary_digits_lib.v` source was present there.
  - ran a load-path experiment under the case `.tmp/`; a file compiled under `-Q .../deps ''` cannot resolve bare `Require Import Foo.` from the parent active Coq directory. So placing compatibility files outside `deps/` would not satisfy the runner command.
- blocker:
  the prompt explicitly marks the active `deps/` directory as read-only and forbids writing staged bare spec deps. Under that boundary, this missing bare-dependency staging cannot be repaired from the agent side.
- impact:
  current mirror is not runner-acceptable yet, even though symexec succeeded and the manual obligation set is small, because the required dependency-ordered `coqc` sequence fails before `goal.v` / `proof_manual.v` can be compiled.

## Reference cases consulted

- `QCP_examples/QCP_demos_LLM/chars.c`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/LLM_bench/Engineering/string/memory.c`
- `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
- `QCP_examples/LLM_bench/Engineering/string/strcat.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260705_0105136413_p079_decimal_to_binary/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260705_0105136413_p079_decimal_to_binary/logs/agent_last_message_20260705_010513.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
