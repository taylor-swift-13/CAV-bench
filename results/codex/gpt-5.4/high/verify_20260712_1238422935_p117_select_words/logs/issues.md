# Issues

## Symexec

- Initial failure: missing loop assertions on the outer scan loop in [verify_20260712_1238422935_p117_select_words.c](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260712_1238422935_p117_select_words/verify_20260712_1238422935_p117_select_words.c).
- Fix: added predicate-first invariants using `select_scan_state_117`, `select_words_rows_heap_117`, and prefix/undef-suffix `CharArray` facts for both copy loops.
- Follow-up simplification: reduced the scope of scratch locals `len`, `addc`, and `w` to cut manual VC noise while preserving behavior.
- Current result: `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260712_1238422935_p117_select_words/verify_20260712_1238422935_p117_select_words.c --no-exec-info` succeeds.

## Coq Import Collision

- Failure during `coqc` of `p117_select_words_goal.v`: bare `Require Import p117_select_words` collided with another compiled workspace's `p117_select_words.vo`.
- Fix inside active case only:
  - copied `deps/p117_select_words.v` to active Coq file `p117_select_words_case.v`
  - changed the C-side import annotation to `Require Import SimpleC.EE.CAV.verify_20260712_1238422935_p117_select_words.p117_select_words_case`
- Current result:
  - `deps/p117_select_words.v` compiles with the prescribed deps command
  - `p117_select_words_case.v` compiles
  - `p117_select_words_goal.v` compiles
  - `p117_select_words_proof_auto.v` compiles

## Remaining Blocker

- `p117_select_words_goal_check.v` still fails because `p117_select_words_proof_manual.v` does not yet supply all required witnesses.
- After the scope-refactor rerun, the missing witness set shrank to 40 items:
  - `proof_of_is_consonant_char_return_wit_1` through `proof_of_is_consonant_char_return_wit_15`
  - `proof_of_select_words_entail_wit_1`
  - `proof_of_select_words_entail_wit_2`
  - `proof_of_select_words_entail_wit_3`
  - `proof_of_select_words_entail_wit_4_1` through `proof_of_select_words_entail_wit_4_7`
  - `proof_of_select_words_entail_wit_5`
  - `proof_of_select_words_entail_wit_6`
  - `proof_of_select_words_entail_wit_7_1` through `proof_of_select_words_entail_wit_7_3`
  - `proof_of_select_words_partial_solve_wit_4_pure`
  - `proof_of_select_words_partial_solve_wit_8_pure`
  - `proof_of_select_words_partial_solve_wit_9_pure`
  - `proof_of_select_words_partial_solve_wit_10_pure`
  - `proof_of_select_words_return_wit_1`
  - `proof_of_select_words_safety_wit_19`
  - `proof_of_select_words_safety_wit_40`
  - `proof_of_select_words_safety_wit_41`
  - `proof_of_select_words_safety_wit_50`
  - `proof_of_select_words_safety_wit_56`

## References Read

- [../skills/verify/SKILL.md](/home/yangfp/CAV/DLC/CAV-bench/skills/verify/SKILL.md)
- [verification-orchestrator/SKILL.md](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/.agents/skills/verification-orchestrator/SKILL.md)
- [annotation-filling/SKILL.md](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-filling/SKILL.md)
- [annotation-checking/SKILL.md](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-checking/SKILL.md)
- [vc-checking/SKILL.md](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/.agents/skills/vc-checking/SKILL.md)
- [vc-proving/SKILL.md](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/.agents/skills/vc-proving/SKILL.md)
- [final-check/SKILL.md](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/.agents/skills/final-check/SKILL.md)
- [builtin-array-string-support.md](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-filling/docs/builtin-array-string-support.md)
- [2DCharPtrArray.c](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/2DCharPtrArray.c)
- [strcpy.c](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/QCP_examples/LLM_bench/Engineering/string/strcpy.c)
- [manacher.c](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/QCP_examples/LLM_bench/Algorithms/manacher/manacher.c)

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_1238422935_p117_select_words/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_1238422935_p117_select_words/logs/verify_audit.json:categories=executable_c_changed,forbidden_import`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_1238422935_p117_select_words/logs/agent_last_message_20260712_123842.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
