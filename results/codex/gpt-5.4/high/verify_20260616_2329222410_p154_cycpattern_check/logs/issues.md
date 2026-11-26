## Issues

- Initial audit failure:
  - `bash SeparationLogic/examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/run_audit.sh`
  - failed in the first `linux-binary/symexec` run with:
    - `Error: Lack of assertions in some paths for the loop!`
    - location: `QCP_examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/verify_20260616_2329222410_p154_cycpattern_check.c:66:4`

- Fix applied in active annotated C:
  - added loop `Inv Assert` blocks for:
    - `rotation_match_at`
    - `rotation_occurs_at_shift`
    - `p154_cycpattern_check`
  - added `where` clauses for:
    - `strlen(a)`
    - `strlen(b)`
    - `rotation_match_at(...)`
    - `rotation_occurs_at_shift(...)`
  - contract blocks and executable C were not changed.

- Result after annotation repair:
  - exact symexec command from the runner now completes successfully.
  - generated files now exist in:
    - `SeparationLogic/examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/`

- Current blocker:
  - dependency-ordered Coq compilation cannot start because the staged read-only deps directory is missing from the active case mirror.
  - confirmed by:
    - `cd SeparationLogic && coqc -Q examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/deps '' ... examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/deps/string_bridge.v`
  - observed failure:
    - `Cannot open examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/deps`
    - `Can't find file ./examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/deps/string_bridge.v`
  - the same active case directory also lacks:
    - `deps/p154_cycpattern_check.v`
  - per prompt boundary, I did not create or edit staged bare deps manually.

- Effect of blocker:
  - `proof_manual.v` was regenerated from symexec and now contains the manual witness skeleton.
  - further manual proof work is not auditable in this workspace because the imported spec module `p154_cycpattern_check` is not staged under the required active `deps/` path.
  - `run_audit.sh` cannot succeed until the active case mirror includes:
    - `SeparationLogic/examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/deps/string_bridge.v`
    - `SeparationLogic/examples/CAV/verify_20260616_2329222410_p154_cycpattern_check/deps/p154_cycpattern_check.v`

- Reference material consulted:
  - `QCP_examples/QCP_demos_LLM/chars.c`
  - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260616_2329222410_p154_cycpattern_check/coq/generated/p154_cycpattern_check_proof_manual.v`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_2329222410_p154_cycpattern_check/logs/agent_last_message_20260616_232922.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
