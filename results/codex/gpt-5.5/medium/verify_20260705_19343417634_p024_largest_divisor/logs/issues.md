# Issues

- Annotation import initially generated `Require Import coins_24`, but no case module provided the required Z-level contract predicates. Added active case support module `coins_24.v` as a thin mathematical wrapper over the staged nat spec in `deps/p024_largest_divisor.v`, and updated the C annotation import to the active logical path.
- Inline Coq definitions in `Extern Coq` are not accepted by the QCP parser, so wrapper definitions were kept in the case support module.
- Manual obligations required pure number-theory helper lemmas for the divisor search invariant and final largest proper divisor specification.
- `qcp-mcp` was unavailable to the annotation subagent; formal `symexec` was used and reached file end. The staged spec is mathematical, not an algorithm mirror.

Resolved:
- Final `symexec` succeeded.
- Dependency, support module, goal, proof_auto, proof_manual, and goal_check compiled in dependency order.
- `p024_largest_divisor_proof_manual.v` and `coins_24.v` contain no `Admitted` or extra `Axiom`.
- Forbidden lemma scan on hand-written files had no hits.
