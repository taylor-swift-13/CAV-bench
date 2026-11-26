# Issues

- Read required workflow material: `../skills/verify/SKILL.md`, QCP skills under `.agents/skills/`, annotation quality/rules docs, vc-proving docs, and final-check docs. Related examples consulted: `QCP_examples/QCP_demos_LLM/chars.c`, `QCP_examples/QCP_demos_LLM/kmp_rel.c`, and proof patterns from `SeparationLogic/examples/QCP_demos_LLM/sll_proof_manual.v`.
- Added a loop invariant for `p098_count_upper` using the mathematical predicate `count_upper_even_upto(i, l)` plus bounds `0 <= count <= i`, preserving the function contract and program implementation.
- Initial manual proof generation placed safety witnesses in both auto and manual proof files; regenerated with a fresh manual file so `proof_auto.v` owns safety/partial witnesses and `proof_manual.v` owns only entail/return witnesses.
- Proved the generated manual VCs using helper lemmas relating `count_upper_even_upto` to the recursive specification `count_upper_even_from`, step lemmas for loop increments, and a non-vowel branch lemma.
- During local checks a stale unrelated CAV workspace had compiled bare-import deps with the same empty logical names (`string_bridge`, `p098_count_upper`), causing duplicate-library errors. Removed only those stale compiled `.vo/.glob/.aux/.vok/.vos` artifacts outside the active deps so the official load path resolves the active case deps.
- Final official symexec and dependency-ordered Coq sequence completed successfully for active case: deps `string_bridge.v`, `p098_count_upper.v`, goal, proof_auto, proof_manual, and goal_check.

No contract/program mismatch blocker was found.
