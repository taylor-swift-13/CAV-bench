# Issues

## Resolved

- Initial C annotation lacked a loop invariant for the output prefix. Added predicate-first invariants tracking `out_l == remove_vowels_prefix(i, l)`, `j == Zlength(out_l)`, input preservation, written output prefix, and unwritten output segment.
- `return_wit_1` was initially unprovable because the final assertion owned `CharArray::full(text, ...)` while the generated return VC needed the pre-state pointer resource. Added `text == text@pre` to the loop invariant and final assertion.
- Manual VCs required proof of prefix filter preservation for vowel branches, append behavior for non-vowels, and the final bridge from `remove_vowels_prefix(len, l)` to `problem_51_spec`. These were discharged in `p051_remove_vowels_proof_manual.v` using local proof assertions only.

## Reference Material Read

- Repo verify skill: `../skills/verify/SKILL.md`
- QCP skills: verification-orchestrator, annotation-filling, annotation-checking, vc-checking, vc-proving, final-check
- QCP docs: annotation rules, predicate-first annotation, common annotation errors, spec quality checklist, builtin array/string support, vc-proving proof tactics, final-check docs
- Case deps: `deps/string_bridge.v`, `deps/p051_remove_vowels.v`

## Final Checks

- Symbolic execution reached end of `p051_remove_vowels`.
- Dependency-ordered `coqc` succeeded for `string_bridge.v`, `p051_remove_vowels.v`, `p051_remove_vowels_goal.v`, `p051_remove_vowels_proof_auto.v`, `p051_remove_vowels_proof_manual.v`, and `p051_remove_vowels_goal_check.v`.
- Formal `p051_remove_vowels_proof_manual.v` has no `Admitted`, no extra `Axiom`, and no forbidden top-level helper definitions.
