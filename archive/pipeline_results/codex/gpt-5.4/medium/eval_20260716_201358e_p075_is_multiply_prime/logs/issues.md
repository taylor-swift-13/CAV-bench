Issue 1: Over-strong precondition in `../mid/humaneval/p075_is_multiply_prime.c`

- Contract location: function `p075_is_multiply_prime`, `Require a < 100 && emp`.
- Reason: the companion predicate `multiply_prime3` defines a mathematical property over integers, and the implementation logic also targets that property. Restricting the domain to `a < 100` excludes many otherwise legitimate inputs where the same mathematical question is meaningful.
- Safety note: this implementation does need some upper-bound style guard to avoid `i * i` signed-overflow UB on very large positive `int` inputs, but `a < 100` is far stronger than the safety condition required for that purpose.
- Judge impact: `Precondition strength = Fail`, which makes the overall spec verdict `Buggy`.

Issue 2: Required QCP doc path missing

- Missing path: `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- Impact: evaluation proceeded using the available eval skill, the spec-quality checklist, the target C file, and the companion `.v` file. This did not block identifying the concrete contract defect above, but the missing required doc is recorded here for completeness.
