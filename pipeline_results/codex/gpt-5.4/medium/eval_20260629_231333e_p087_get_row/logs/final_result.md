Precondition strength: Pass — the `Require` matches the visible shape constraints and the exact overflow/allocation bounds needed for `total_cells` and `2 * total_cells`.
Precondition safety: Pass — nonnegative row sizes, consistent row/length relations, valid array resources, and `2 * sum(size_l) < INT_MAX` cover the visible UB risks in summation, allocation, and indexing.
Postcondition strength: Pass — the `Ensure` specifies exactly which `(row, col)` pairs are returned, their order, the returned array length, and preservation of the input arrays.
Soundness: Pass — the implementation scans every cell once in row-ascending / column-descending order and appends exactly the matching coordinates, matching the stated postcondition.
Parameter coverage: Pass — `lst`, `row_sizes`, `rows`, and `x` all materially constrain the result and are reflected in the contract.
Path coverage: Pass — the contract covers empty matrices, empty rows, no-match cases, and arbitrary match distributions without leaving branch outcomes underspecified.
Completeness: Pass — every match must appear, every output entry must be a genuine match, duplicates are excluded by the strict ordering clause, and no external semantic predicate is left undefined.

Spec verdict: Correct
Judge verdict: Pass
Final Result: Success
