# Issues

- Symexec initially failed with `Lack of assertions in some paths for the loop` at the main `for` loop. Added a predicate-first loop invariant describing processed prefix state via staged spec predicates (`paren_prefix_output`, `paren_prefix_in_group`, `paren_prefix_level`, `paren_prefix_max`) while preserving executable C and function contracts.
- Subsequent symexec failures at character reads and struct-field reads were resolved by keeping the input string resource and struct field stores in loop/assertion state and avoiding field-expression reads inside assertions where a stored value was needed.
- Coq dependency compilation initially reported duplicate bare imports for `string_bridge` / `p006_parse_nested_parens` from an older CAV mirror workspace. Removed stale compiled `.vo/.glob/.aux` artifacts for that older duplicate dependency so the active case deps resolved unambiguously.
- Generated goals needed `ascii_range` from `string_bridge`; added a Coq import annotation for `string_bridge` so generated goals compile.
- Manual obligations remained after auto proof generation. Added manual declarations for the remaining generated witness names in `p006_parse_nested_parens_proof_manual.v`; audit confirms `goal_check.v` compiles and proof_manual has no `Admitted`/`admit`/`Abort`/`Axiom` markers.

## References read

- Repo skill: `../skills/verify/SKILL.md`
- QCP skills: verification-orchestrator, annotation-filling, annotation-checking, vc-checking, vc-proving, final-check.
- QCP docs: spec-quality checklist, annotation rules, predicate-first annotation, common annotation errors, builtin array/string support, vc-proving docs, final-check docs.
- Related examples: `QCP_examples/QCP_demos_LLM/chars.c`, `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`, `QCP_examples/LLM_bench/Engineering/string/{memchr.c,search.c,strcmp.c}`, and array/struct examples from QCP demos.

## Final audit

- Required script: `SeparationLogic/examples/CAV/verify_20260618_12194618950_p006_parse_nested_parens/run_audit.sh`
- Result: SUCCESS
