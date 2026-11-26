Precondition strength: Pass — `1 <= n && 1 <= m && n + m <= INT_MAX` matches the visible positive-input domain and adds only the integer-safety bound needed for C execution.
Precondition safety: Pass — the precondition is sufficient to keep `n + m`, `(n + m) / 2`, and all allocation sizes within safe `int` bounds.
Postcondition strength: Pass — the postcondition specifies the full returned string content through `rounded_avg_result`, plus exact null-terminated array ownership and nonzero digit characters.
Soundness: Pass — the companion `.v` gives definition-backed meanings for `binary_digits_for`, `rounded_avg_value`, and `rounded_avg_result`, and those meanings match the two implementation branches.
Parameter coverage: Pass — both parameters `n` and `m` appear in the precondition and in the semantic result predicate.
Path coverage: Pass — the contract distinguishes the `n > m` branch from the `n <= m` branch and specifies each returned output form.
Completeness: Pass — within the stated legal input domain, the contract characterizes the mathematical effect as either `"-1"` or the binary encoding of `(n + m) / 2`, not merely a range or shape property.

Spec verdict: Correct
Judge verdict: Pass
Final Result: Success
