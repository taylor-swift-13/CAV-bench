Precondition strength: Fail - The `Require` clause excludes `number == 3.4028235e38f` via a strict upper bound that is not needed to state the target mathematical effect.
Precondition safety: Pass - Excluding NaN and non-finite behavior is safety-aligned, and no additional unsafe memory obligations are missing in this scalar function.
Postcondition strength: Pass - The companion predicate precisely states that the result is the fractional part, constrained to `[0, 1)` with an integer interval witness.
Soundness: Pass - On the admitted domain, `number - floorf(number)` matches the companion predicate's fractional-part characterization.
Parameter coverage: Pass - The single parameter `number` is explicitly constrained and related to the return value.
Path coverage: Pass - The function has a single execution path, and the postcondition covers that path's result.
Completeness: Fail - Because the precondition unnecessarily narrows the visible nonnegative floating-point domain, the contract does not fully characterize all otherwise legal inputs suggested by the task/function semantics.

Spec verdict: Buggy
Judge verdict: Fail
Final Result: Fail
