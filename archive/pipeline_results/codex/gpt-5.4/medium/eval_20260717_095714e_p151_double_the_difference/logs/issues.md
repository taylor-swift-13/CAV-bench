# Issues

1. `Postcondition strength` / `Completeness` / `Soundness` fail.
   The core semantic predicate `accepted_odd_square_value` in `../mid/humaneval/p151_double_the_difference.v:41-46` encodes `((x - float_of_Z r) <? eps)%float = true`, which is only a one-sided upper-bound check. Any positive float sufficiently below an odd integer can satisfy it once `he_round_spec` chooses that odd integer. For example, `x = 0.6` and `r = 1` satisfy `he_round_spec` from `../mid/humaneval/p151_double_the_difference.v:23-39`, and then `0.6 - 1 < 1e-4` is true, so the spec counts contribution `1` even though the value is not mathematically an odd integer and is not within `1e-4` by absolute distance. This mirrors the implementation branch at `../mid/humaneval/p151_double_the_difference.c:31-33` instead of stating the intended mathematical effect.

2. `Path coverage` fails.
   The contract distinguishes contributions only through the same implementation-shaped test used in the loop body: round, then check positivity, oddness, and a one-sided threshold. That is an algorithm-derived partition, not a predicate-first characterization of which list elements should contribute. Per the QCP spec-quality guidance, this is too close to an algorithm mirror and does not justify that the result means “sum of squares of the intended elements” independently of this particular control flow.

3. `Precondition strength` fails.
   `p151_double_the_difference_pre` in `../mid/humaneval/p151_double_the_difference.v:68-72` requires existence of rounding witnesses and a bounded contribution sum before the call. This excludes legal-looking inputs unless they are already packaged with the spec’s implementation-shaped witness relation. A functional precondition should state only true domain/safety requirements, not require the semantic decomposition that the function itself is supposed to establish.

4. Requested QCP doc path missing.
   The required file `.agents/skills/annotation-filling/docs/predicate-first-annotation.md` was not present at that exact path. The review therefore used the exact repo-level eval skill, the required checklist at `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`, and the closest available predicate-first warning document `.agents/skills/annotation-filling/docs/incorrect-examples/algorithm-mirror.md`. This does not change the substantive verdict above, but the missing requested path is noted for auditability.
