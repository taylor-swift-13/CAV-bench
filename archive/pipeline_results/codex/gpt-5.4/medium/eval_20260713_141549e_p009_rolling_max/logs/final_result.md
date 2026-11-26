Spec verdict: Correct
Judge verdict: Pass
Final Result: Success

Precondition strength: Pass - `out_size == numbers_size` and the array-shape requirements match the function's intended domain, and `numbers_size < INT_MAX` is a precise integer-safety condition for the `int` loop counter.
Precondition safety: Pass - the contract guarantees valid readable input elements, valid writable output slots, matched bounds for all indexed accesses, and prevents loop-counter overflow.
Postcondition strength: Pass - for each prefix `0..i`, `l_out[i]` is required to equal some prefix element and to be at least every prefix element, which fully characterizes the prefix maximum.
Soundness: Pass - the implementation maintains a running maximum and stores it into `out[i]`, exactly matching the quantified postcondition.
Parameter coverage: Pass - the contract constrains and returns `numbers`, `numbers_size`, `out`, `out_size`, and `__return`.
Path coverage: Pass - the postcondition abstracts both branches of the `if (numbers[i] > max)` update and covers all loop iterations.
Completeness: Pass - within the stated domain, the contract fixes the full mathematical content of every output element and the returned pointer.
