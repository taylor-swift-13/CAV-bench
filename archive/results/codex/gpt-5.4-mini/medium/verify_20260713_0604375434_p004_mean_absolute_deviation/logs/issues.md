# Issues

## contract_program_mismatch_blocker

- Case: `p004_mean_absolute_deviation`
- Target function: `p004_mean_absolute_deviation`
- Evidence:
  - Direct `symexec` on the staged mirror C file failed immediately at the header prelude with `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT` on line 1.
  - A temp probe copy in `logs/.tmp/` could be parsed after replacing the raw system include prelude, but the verification path then stalled on the array read precondition for the float buffer.
  - The body computes `sum += numbers[i];`, `avg = sum / numbers_size;`, then `msum += abs(numbers[i] - avg);`.
- Mismatch:
  - The program calls integer `abs` on a floating-point expression.
  - In C, that converts the float difference to `int` before taking the absolute value.
  - A natural mean-absolute-deviation contract over floating-point inputs would require absolute values of the real/float differences, not truncation-to-int followed by `abs`.
- Concrete counterexample:
  - For inputs `[0.5, 1.5]`, the average is `1.0`.
  - True mean absolute deviation is `0.5`.
  - The program's `abs(numbers[i] - avg)` path truncates each difference to `0`, so it returns `0`.
- Why annotation/proof cannot fix it:
  - The executable body itself uses the wrong absolute-value operator for the natural MAD specification.
  - This is not a missing lemma or missing invariant; it is a source-semantics mismatch.
  - Any contract that states true floating-point MAD would be false for this program.

Final classification: `contract_program_mismatch_blocker`

Final Result: Fail
