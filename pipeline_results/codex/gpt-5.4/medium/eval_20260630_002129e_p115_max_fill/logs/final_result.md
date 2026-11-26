Spec verdict: Buggy
Judge verdict: Fail

- Precondition strength: Fail — `../mid/humaneval/p115_max_fill.c:14-16` adds unexplained upper bounds and excludes zero-sized cases, so the contract narrows the visible domain beyond what the input file justifies.
- Precondition safety: Pass — positivity of `capacity`, row-shape constraints, binary-element constraints, and the array resource predicate are coherent safety assumptions for the C code.
- Postcondition strength: Pass — `../mid/humaneval/p115_max_fill.c:21-27` states the mathematical result as the sum over rows of `ceil(sum(rows[i]) / capacity)`, which is the full effect of the function on the visible domain.
- Soundness: Pass — the implementation computes each row sum and adds `(sum - 1) / capacity + 1` when `sum > 0`, which is equivalent to the postcondition's nonnegative ceiling formula.
- Parameter coverage: Pass — the contract constrains and uses `rows`, `grid_rows`, `grid_cols`, and `capacity`; no behaviorally relevant parameter is left semantically unconstrained on the accepted domain.
- Path coverage: Pass — both `sum == 0` and `sum > 0` rows are captured by the single ceiling formula, so the branch structure does not leave an uncovered behavioral case.
- Completeness: Pass — within the accepted input domain, the contract determines the returned value completely and preserves the input grid resource.

Final Result: Fail
