## issue-1

- phase: vc-proving
- status: open
- symptom: `p069_search_proof_manual.v` still contains all 15 generated `Admitted` placeholders after the required single symexec run.
- first blocked witness: `proof_of_p069_search_safety_wit_14`
- detail:
  `p069_search_safety_wit_14` reduces to proving an arithmetic bound on `Znth (j - 0) cnts_l 0 + 1` from `search_inner_state_69`.
  The generated spec only exposes `cnts_l = update_first_count_69 ... (counts_for_values_69 ...)` and `has = if has_first_69 ... then 1 else 0`.
  A workable proof path appears to require an inline proof that `has_first_69 fuel x vals = false` implies `update_first_count_69 fuel x vals cnts = cnts`, then a separate bound on the corresponding `counts_for_values_69` entry.
- impact:
  No manual witness was completed, so `proof_manual.v`, `goal_check.v`, and final-check were not advanced.
- commands run:
  1. `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/proof_20260624_1332231385_p069_search/p069_search_goal.v --proof-auto-file=SeparationLogic/examples/CAV/proof_20260624_1332231385_p069_search/p069_search_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/proof_20260624_1332231385_p069_search/p069_search_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.proof_20260624_1332231385_p069_search -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/proof_20260624_1332231385_p069_search/proof_20260624_1332231385_p069_search.c --no-exec-info`
  2. `cd SeparationLogic && coqc -Q examples/CAV/proof_20260624_1332231385_p069_search/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260624_1332231385_p069_search/deps/p069_search.v`
  3. `cd SeparationLogic && coqc -Q examples/CAV/proof_20260624_1332231385_p069_search/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260624_1332231385_p069_search/p069_search_goal.v`
- references read:
  - `../skills/verify/SKILL.md`
  - `.agents/skills/verification-orchestrator/SKILL.md`
  - `.agents/skills/annotation-filling/SKILL.md`
  - `.agents/skills/annotation-checking/SKILL.md`
  - `.agents/skills/vc-checking/SKILL.md`
  - `.agents/skills/vc-proving/SKILL.md`
  - `.agents/skills/final-check/SKILL.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/vc-proving/docs/use-notes.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/vc-proving/docs/reference-cases.md`
  - `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/vc-proving/docs/refinement-vc-tutorial/safeExec_proof_tutorial.md`
  - `.agents/skills/vc-proving/docs/refinement-vc-tutorial/refinement_proof_tutorial.md`
  - `.agents/skills/vc-proving/docs/refinement-vc-tutorial/spatial_proof_tutorial.md`
  - `.agents/skills/final-check/docs/use-notes.md`
  - `.agents/skills/final-check/docs/symexec-refresh.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`
  - `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260624_1332231385_p069_search/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260624_1332231385_p069_search/logs/agent_last_message_20260624_133223.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
