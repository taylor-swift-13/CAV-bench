Issue 1: Over-strong precondition in the function contract.

- Location: `mid/humaneval/p031_is_prime.c:31-33`, `mid/humaneval/p031_is_prime.v:6-7`
- Contract requires `problem_31_pre(n)`, i.e. `n <= 3037000499`.
- The target behavior in the prompt is simple primality over the integer input and does not state such a small upper bound.
- This bound is also not the precise bound needed for C signed-overflow safety. The loop guard is `i * i <= n`; avoiding UB only requires preventing evaluation of `i * i` once `i > floor(sqrt(LLONG_MAX)) = 3037000499`, which allows inputs up to `3037000499^2 - 1 = 9223372030926249000`.
- As written, the contract excludes a very large set of otherwise safe and semantically valid inputs such as `n = 1000000000000`, so the spec is not complete for the natural problem domain and the precondition is stronger than necessary for safety.
