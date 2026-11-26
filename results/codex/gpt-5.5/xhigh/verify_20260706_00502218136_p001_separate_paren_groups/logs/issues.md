# Issues

- Annotation quality gate: the annotation subagent reported the staged read-only spec is scanner-model driven (`paren_step_1` / `paren_state_nat_1`) and that `paren_safe_input_1` carries the final `problem_1_spec_z` fact. The active deps file is runner-staged and read-only, so this was not rewritten. Official symexec still reached the end, and VC checking classified all generated manual obligations as proofable under the staged contract.
- Local Coq load-path collision: the runner-style broad `-R examples SimpleC.EE` command saw stale bare `p001_separate_paren_groups.vo` files from unrelated CAV workspaces. To validate this case without touching unrelated workspaces, final local coqc used a case-only overlay under the active Coq `.tmp` directory plus the active deps directory. The target `.v` contents compiled through `goal_check`.
- Read-only deps audit note: `deps/p001_separate_paren_groups.v` contains a pre-existing forbidden-name occurrence `derivable1_sepcon_comm` inside staged helper `paren_rows_heap_1_app_single`. The official manual proof does not contain forbidden lemma names and introduces no helper lemmas or axioms.
- No `contract_program_mismatch_blocker` was confirmed.

Final Result: Success
