## Issues

1. `Precondition strength` fails at `../mid/humaneval/p059_largest_prime_factor.c:12` because `! prime(n)` excludes prime inputs. For the target behavior implied by the function name and implementation, prime `n >= 2` is a valid case and the correct result is `n` itself.

2. `Precondition strength` also fails at `../mid/humaneval/p059_largest_prime_factor.c:13` because `exists p, LargestPrimeFactor(n, p)` assumes the core mathematical existence fact in the precondition instead of specifying it as a consequence. Under the QCP spec-quality rules, this is stronger than a safety precondition and narrows the intended semantic domain.

3. `Parameter coverage` fails because the contract does not cover inputs where `n` is prime, even though the code handles that path by returning `n`.

4. `Path coverage` fails because the prime-input execution path is omitted from the contract by the `! prime(n)` guard.

5. `Completeness` fails on the intended domain `n >= 2` because the contract does not characterize the function on prime inputs.

No missing-definition issue was found: `prime` and `LargestPrimeFactor` are definition-only predicates in `../mid/humaneval/p059_largest_prime_factor.v:8-15`.
