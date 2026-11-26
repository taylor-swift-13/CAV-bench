1. `Postcondition strength` / `Completeness` / `Soundness` fail at `../mid/humaneval/p046_fib4.c:24-25` together with `../mid/humaneval/p046_fib4.v:5-24`.
   The contract's only functional claim is `__return == fib4_value(n0)`, but `fib4_value` is defined via `fib4_steps`, a step-by-step recurrence state machine that mirrors the implementation loop. Under the QCP spec-quality checklist and predicate-first rules, this is an algorithm mirror rather than an independent mathematical characterization of the Fib4 sequence.

2. `Path coverage` fail at `../mid/humaneval/p046_fib4.c:28-55` together with `../mid/humaneval/p046_fib4.v:5-24`.
   The contract does not expose the branch-wise mathematical meaning of the four base cases and the recurrence as a property of the target sequence; it delegates all behavior to the mirrored Coq executor. This leaves the spec unable to explain what the function computes except by replaying the same algorithm.

3. `Precondition strength` and `Precondition safety` pass at `../mid/humaneval/p046_fib4.c:20-23`.
   `0 <= n0` matches the problem-domain indices, and `n0 <= 35` is justified by 32-bit integer safety: `fib4(35) = 1385860764` is in range while `fib4(36) = 2671332512` exceeds `INT_MAX`.
