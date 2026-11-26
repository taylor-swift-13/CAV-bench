Precondition strength: Fail

- Location: `../mid/humaneval/p075_is_multiply_prime.c:10-11`
- Contract: `Require 0 <= a && a < 100 && emp`
- Issue: the spec restricts the function to `0 <= a < 100`, but the intended mathematical result is expressed by `multiply_prime3 : Z -> Prop` in the companion file and does not itself impose this bound. For inputs such as negative integers or values `>= 100`, the contract excludes cases that are still semantically meaningful for the target predicate.
- Why this matters: under the QCP spec-quality rules, a function contract should characterize the mathematical effect, not narrow the domain beyond stated problem constraints or precise safety needs. The `< 100` bound is stronger than the mathematical property in `../mid/humaneval/p075_is_multiply_prime.v:10-15`.

No other semantic adequacy issues were identified in the visible contract. The external predicate `multiply_prime3` is definition-backed in the companion `.v` file and states a mathematical property rather than an algorithm mirror.
