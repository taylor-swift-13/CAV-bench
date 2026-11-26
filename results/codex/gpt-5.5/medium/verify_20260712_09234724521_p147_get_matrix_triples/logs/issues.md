# Issues

## staged_dep_syntax_blocker

- Scope: `SeparationLogic/examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/deps/p147_get_matrix_triples.v`
- Final-check gate: original dependency compilation
- Command:
  `cd SeparationLogic && coqc -Q examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R stdlib SimpleC.StdLib -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/deps/p147_get_matrix_triples.v`
- Error:
  `Syntax Error: Lexer: Unterminated comment`
- Impact: the runner-required final-check sequence compiles this dependency before the generated goal/proof files, so the case cannot pass final-check in the current mirror.
- Boundary: the active QCP deps directory is explicitly read-only in the runner prompt, so this file was not modified.

## annotation_missing_loop_invariants

- Scope: `QCP_examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/verify_20260712_09234724521_p147_get_matrix_triples.c`
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/p147_get_matrix_triples_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/p147_get_matrix_triples_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/p147_get_matrix_triples_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260712_09234724521_p147_get_matrix_triples -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260712_09234724521_p147_get_matrix_triples/verify_20260712_09234724521_p147_get_matrix_triples.c --no-exec-info`
- Error:
  `Lack of assertions in some paths for the loop`
- Location:
  `verify_20260712_09234724521_p147_get_matrix_triples.c:51:12`
- Resolution status: not edited further because the staged dependency blocker prevents the required final-check sequence from reaching generated targets even if loop annotations are added.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- Required QCP docs listed in the runner prompt, including annotation rules, predicate-first annotation, spec-quality checklist, VC proving docs, final-check docs, and forbidden lemma list.

## Agent Protocol Violation

- Reason: `agent_declared_fail_without_contract_program_mismatch_blocker`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_09234724521_p147_get_matrix_triples/logs/verify_audit.json:categories=input_v_changed_after_bootstrap`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_09234724521_p147_get_matrix_triples/logs/agent_last_message_20260712_092347.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
