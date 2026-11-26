# Issues

- Date: July 17, 2026.
- `coqc -v` reports `The Coq Proof Assistant, version 8.20.1`.
- The runner-provided `symexec` command succeeded on `QCP_examples/CAV/verify_20260717_142908467_p092_any_int/verify_20260717_142908467_p092_any_int.c` and generated the four target `.v` files in the active Coq directory.
- `p092_any_int_proof_manual.v` initially contained 10 manual obligations with `Abort.` / `Admitted.` placeholders:
  `any_int_safety_wit_{7,8,9}` and `any_int_return_wit_{1,2,3,4,5,6,7}`.
- The finished proofs are all pure arithmetic / logical proofs. The working pattern was:
  `pre_process; entailer!; unfold ...; nia` for entailment goals, and direct `unfold ...; intros; ...` for pure split goals.
- Official references read before proof editing:
  `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
  `SeparationLogic/examples/QCP_demos_LLM/bst_insert_rec_proof_manual.v`

## Environment Issue Observed During Official In-Place Replay

- The official in-place command for `p092_any_int_goal.v` failed in this repository state with:
  `Required library p092_any_int matches several files in path`
- The conflicting stale compiled artifact is outside the active case workspace:
  `SeparationLogic/examples/CAV/proof_20260716_20522322799_p092_any_int/deps/p092_any_int.vo`
- The active case's own dependency object is:
  `SeparationLogic/examples/CAV/verify_20260717_142908467_p092_any_int/deps/p092_any_int.vo`
- Because both compiled objects expose the same bare logical library name `p092_any_int`, downstream official in-place `coqc` commands for `p092_any_int_goal.v`, `p092_any_int_proof_auto.v`, `p092_any_int_proof_manual.v`, and `p092_any_int_goal_check.v` are polluted by that repo-global load-path collision.

## Case-Local Validation Performed

- To validate the active case without touching unrelated workspaces, I built an isolated checker under:
  `SeparationLogic/examples/CAV/verify_20260717_142908467_p092_any_int/.tmp/isolated_check/SeparationLogic`
- That isolated checker copied only the active case files and symlinked shared read-only libraries, then successfully compiled in dependency order:
  `deps/p092_any_int.v`
  `p092_any_int_goal.v`
  `p092_any_int_proof_auto.v`
  `p092_any_int_proof_manual.v`
  `p092_any_int_goal_check.v`
- `rg -n '\bAdmitted\.|\bAxiom\b|\bAbort\.'` on the active `p092_any_int_proof_manual.v` returned no matches.

Final Result: Success
