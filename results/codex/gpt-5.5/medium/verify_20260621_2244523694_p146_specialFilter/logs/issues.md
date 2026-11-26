# Issues

- Initial annotation lacked loop invariants. `annotation-subagent` added predicate-first invariants using the existing staged predicates: `special_filter_prefix`, `first_digit_state`, `special_number_c`, and `not_special_number_c`.
- First generated VC set exposed annotation gaps: `entail_wit_7` lacked live `first` / `last` facts at the special branch, and `entail_wit_10_*` lacked `nums_size < INT_MAX`. A second annotation round preserved those facts and removed the `entail_wit_10_*` manual obligations after symexec refresh.
- Manual proof obligations remained for prefix counting, first-digit loop state, digit classification, overflow safety, and return correctness. `vc-proving-subagent` completed these in scratch using local proof blocks only; the official manual now contains only the ten witness lemma proofs.

Reference material used: repo CAV verify skill, QCP verification-orchestrator, annotation-filling/checking docs, vc-checking/proving docs, final-check docs, and the staged dependency `deps/p146_specialFilter.v`.
