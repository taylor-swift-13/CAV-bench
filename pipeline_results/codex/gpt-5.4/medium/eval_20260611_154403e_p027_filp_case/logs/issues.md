Issue 1: Precondition is too strong for the stated task domain.

- Location: `../mid/humaneval/p027_filp_case.c:32-36`
- The contract requires every input character to satisfy `0 < Znth(k, l, 0) < 128`.
- The task statement only says "for a given string, flip lowercase characters to uppercase and uppercase to lowercase"; it does not restrict the input string to 7-bit ASCII.
- This extra restriction is not needed for memory safety, integer safety, or the function's control flow. The implementation safely leaves non-alphabetic bytes unchanged because it only checks ASCII letter ranges before writing the same byte back.
- Under the QCP spec-quality rules, excluding otherwise legal inputs without a task-level or safety-level justification makes `Precondition strength` fail and prevents an overall `Correct` verdict.
