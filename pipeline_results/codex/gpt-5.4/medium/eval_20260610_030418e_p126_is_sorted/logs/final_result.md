Precondition strength: Pass - The `Require` matches the stated HumanEval domain by admitting exactly non-negative integer lists of length `lst_size`, and it adds no extra semantic restriction beyond memory ownership and size consistency.
Precondition safety: Pass - `0 <= lst_size <= INT_MAX` with `IntArray::full(lst, lst_size, input_l)` is sufficient for all loop bounds and array reads at `i`, `i - 1`, and `i - 2` in the implementation.
Postcondition strength: Pass - The `Ensure` preserves the full input array and characterizes the return value exactly through `problem_126_spec(input_l, true/false)`, which captures sortedness and the duplicate bound.
Soundness: Pass - The code returns `0` exactly on a descending adjacent pair or a third occurrence in a sorted run, and otherwise returns `1`; this matches `problem_126_spec` because, on sorted inputs, any value occurring more than twice necessarily appears in some consecutive triple.
Parameter coverage: Pass - The contract relates both parameters, `lst` and `lst_size`, to the logical list `input_l` and to the returned boolean result.
Path coverage: Pass - The postcondition covers both early-return failure paths and the final success path without leaving any control-flow outcome unspecified.
Completeness: Pass - On the legal input domain from the problem statement and companion precondition, the contract fully characterizes the observable behavior of `p126_is_sorted`.

Spec verdict: Correct
Judge verdict: Pass
Final Result: Success
