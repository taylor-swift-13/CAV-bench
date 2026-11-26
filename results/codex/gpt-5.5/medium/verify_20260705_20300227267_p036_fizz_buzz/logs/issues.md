# Issues

## Resolved

- Generated Coq initially failed at `p036_fizz_buzz_goal.v` with `Cannot find a physical path bound to logical path coins_36`.
  - Cause: the C annotation imports `coins_36` and uses Z-level symbols `fizzbuzz_upto`, `count_digit7`, and `problem_36_spec_z`, while the staged bare dependency is `deps/p036_fizz_buzz.v` with nat-level names.
  - Fix: added active-case Coq spec bridge `SeparationLogic/examples/CAV/verify_20260705_20300227267_p036_fizz_buzz/coins_36.v` defining the required Z-level mathematical predicates and proved recurrence/bound lemmas.

- `p036_fizz_buzz_proof_manual.v` contained admitted manual obligations.
  - Fix: replaced all `Admitted` manual witnesses with real proofs using the case-local `coins_36` lemmas, `pre_process`, `split_pure_spatial`, `split_pures`, `dump_pre_spatial`, `cancel`, `sep_apply`, `lia`, and `nia`.
  - Split-goal stubs with `Abort` remain generated unused stubs, not accepted obligations.

## References Read

- Repo/QCP skills requested in the prompt.
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
