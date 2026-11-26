Issue 1: Over-strong precondition excludes prime inputs.

- Location: `../mid/humaneval/p059_largest_prime_factor.c:4-8`
- Problem: `Require` includes `(exists p, 2 <= p && p < n && n % p == 0)`, which restricts the function to composite `n`.
- Why this is inadequate: For the task meaning implied by `p059_largest_prime_factor`, prime inputs with `n > 1` are legitimate and should return `n` itself as the largest prime factor. The implementation also follows that behavior because the loop performs no division when `n` is prime and then returns `n`.
- Spec-quality impact: This violates the spec-quality requirement that the contract characterize the mathematical effect over the intended legal input domain, rather than unnecessarily shrinking that domain.

Issue 2: Incomplete path/domain coverage caused by the same precondition.

- Location: `../mid/humaneval/p059_largest_prime_factor.c:4-20`
- Problem: The contract does not specify behavior for the prime-input execution path.
- Why this is inadequate: The returned value on prime inputs is mathematically meaningful and observationally distinct, but that path is outside the contract domain, so the spec is incomplete for the apparent task semantics.
