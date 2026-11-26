Precondition strength: Pass - The contract's input bounds match the companion precondition exactly and do not exclude any input admitted by the stated domain.
Precondition safety: Pass - The precondition is sufficient for memory and integer safety, and the fixed allocation size and arithmetic stay safely within `int` range on the stated domain.
Postcondition strength: Pass - The postcondition fixes the returned shape, size, backing array contents, and exact functional relation through `problem_159_spec`.
Soundness: Pass - Each implementation branch establishes the corresponding disjunct of `problem_159_spec`, with the returned array contents matching the code exactly.
Parameter coverage: Pass - The contract constrains and relates all three inputs `number`, `need`, and `remaining` to the result.
Path coverage: Pass - The postcondition covers both control-flow paths: `need > remaining` and `need <= remaining`.
Completeness: Pass - On the stated input domain, the contract fully characterizes the observable result and leaves no underspecified successful behavior.

Spec verdict: Correct
Judge verdict: Pass
Final Result: Success
