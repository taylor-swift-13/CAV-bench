## Issues

- issue: manual proof obligations in `p063_fibfib_proof_manual.v` were generated with 8 `Admitted` holes after the single required symexec run.
  resolution: replaced all 8 holes with real proofs for:
    `p063_fibfib_safety_wit_11`,
    `p063_fibfib_safety_wit_12`,
    `p063_fibfib_entail_wit_1`,
    `p063_fibfib_entail_wit_2`,
    `p063_fibfib_return_wit_1`,
    `p063_fibfib_return_wit_2`,
    `p063_fibfib_return_wit_3`,
    `p063_fibfib_return_wit_4`.

- issue: direct `coqc` on `proof_auto.v` / `proof_manual.v` initially needed a case-local loadpath check during debugging.
  resolution: after compiling the case in dependency order, the case-provided `run_audit.sh` completed successfully with the repository's standard audit commands.

- issue: final cleanup left `SeparationLogic/examples/CAV/proof_20260624_1106411974_p063_fibfib/logs/.tmp`.
  resolution: all case-local `.aux` files were removed. `logs/.tmp` is a live environment-mounted directory (`codex-bwrap-synthetic-mount-targets-1000` etc.), not a proof scratch artifact produced by this case, and `rmdir` failed with `Device or resource busy`.

- references-read:
  `../skills/verify/SKILL.md`
  `.agents/skills/verification-orchestrator/SKILL.md`
  `.agents/skills/annotation-filling/SKILL.md`
  `.agents/skills/annotation-checking/SKILL.md`
  `.agents/skills/vc-checking/SKILL.md`
  `.agents/skills/vc-proving/SKILL.md`
  `.agents/skills/final-check/SKILL.md`
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/annotation-filling/docs/annotation-rules.md`
  `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  `.agents/skills/verification-orchestrator/docs/use-notes.md`
  `.agents/skills/verification-orchestrator/docs/phase-ownership.md`
  `.agents/skills/verification-orchestrator/docs/state-machine.md`
  `.agents/skills/verification-orchestrator/docs/artifact-templates.md`
  `.agents/skills/verification-orchestrator/docs/delegation-contracts.md`
  `.agents/skills/verification-orchestrator/docs/invalidation-rules.md`
  `.agents/skills/vc-proving/docs/use-notes.md`
  `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/vc-proving/docs/reference-cases.md`
  `.agents/skills/final-check/docs/use-notes.md`
  `.agents/skills/final-check/docs/symexec-refresh.md`
  `.agents/skills/final-check/docs/coq-compilation.md`
  `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
  `SeparationLogic/examples/QCP_demos_LLM/bst_insert_proof_manual.v`
  `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
  `SeparationLogic/examples/QCP_demos_LLM/swap_proof_manual.v`
  `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v`

Final Result: Success
