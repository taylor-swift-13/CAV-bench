# Issues

- Initial audit failed during symexec because the `while (n > 0)` loop had no invariant (`Lack of assertions in some paths for the loop`).
  - Fix: added predicate-first loop invariant tracking `digits_state(n, prod, has) = digits_state(n@pre, 1, 0)`, bounds for `n/prod/has`, and the original tail product bound.
- Subsequent symexec exposed missing branch facts for the odd digit update and loop exit.
  - Fix: added assertions after digit extraction, in the odd branch, and after loop exit, including quotient/remainder bounds and product-state facts needed by generated VCs.
- Manual VCs required arithmetic facts about `Z.rem`, `Z.odd`, quotient fuel stability, and final `digits_state` cases.
  - Fix: proved helper lemmas inside `p131_digits_proof_manual.v` and completed all manual obligations generated for entail/return witnesses.
- Audit once failed at `goal_check` due to duplicate manual proof for `proof_of_p131_digits_safety_wit_12`, which symexec had moved to `proof_auto.v` after annotation strengthening.
  - Fix: removed the duplicate manual lemma; `proof_auto.v` keeps the generated admitted auto proof as allowed by workflow.

## References read

- Repo skill: `../skills/verify/SKILL.md`.
- QCP skills/docs requested in prompt, including annotation rules/checking, VC proving tactics, and final check docs.
- Related examples searched/read: `QCP_examples/QCP_demos_LLM/simple_arith/Always_pos.c`, `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v` and allowed example searches for `Z.quot`/`Z.rem` proof patterns.

## Final audit

- Command: `bash SeparationLogic/examples/CAV/verify_20260617_1205269927_p131_digits/run_audit.sh`
- Result: success (`[audit] SUCCESS`).
