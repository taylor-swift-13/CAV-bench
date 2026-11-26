RTE/UB audit:
- Kept `0 <= Zlength(str)` and `Zlength(str) <= 1073741822` so `cur_len + 2`, `cur_cap * 2`, `out_cap * 2`, `cur_len + 1`, and the copied row lengths stay within signed `int` range.
- Kept the required string-side conditions together: `CharArray::full(paren_string, Zlength(str) + 1, app(str, cons(0, nil)))` plus the interior nonzero condition on every `str[k]`.
- Required `exists full_rows, SeparatedParenGroups(str, full_rows)` so the input is a space-filtered concatenation of balanced top-level parenthesis groups; this excludes `level` underflow during the scan and unfinished groups at function exit.
- Kept the result spec prefix-permissive through `RowsPrefix(rows, full_rows)` so allocation-failure early returns remain admissible.

Retry-7 repair summary:
- Replaced the unsupported struct-valued return contract with the QCP-friendly pattern `char **p001_separate_paren_groups(const char *paren_string, int *returnSize)`.
- Followed the official `sortArray(..., returnSize)` style by requiring `has_int_permission(returnSize)` and specifying `*returnSize == Zlength(rows)` in the postcondition.
- Kept `../mid/humaneval/p001_separate_paren_groups.c` at function-contract level only; there are no `Inv`, `Assert`, `which implies`, or other verify-stage annotations.
- Kept root includes bare for the QCP headers.
- Left `../mid/humaneval/p001_separate_paren_groups.v` definition-only.

Behavior-preserving rewrite note:
- The original reference implementation returned a `StringArray` struct by value.
- The retry-7 contract rewrites the interface to a pointer return plus size out-parameter because the earlier struct-return postconditions repeatedly failed the QCP parser with `Cannot take the address of an rvalue`.
- The produced observable result is preserved: returned row pointer array plus returned size still represent the separated parenthesis groups, including partial-prefix results on allocation failure.

Doc-path note:
- The requested filenames under `.agents/skills/annotation-filling/docs/` do not exist verbatim in this checkout.
- Read the same-directory equivalents instead:
  - `.agents/skills/annotation-filling/docs/annotation-guide.md`
  - `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  - `.agents/skills/annotation-filling/docs/array-string-guide.md`
  - `.agents/skills/annotation-filling/docs/qcp-reference-guide.md`
  - `.agents/skills/annotation-filling/docs/correct-examples/binary-search-annotation.md`
  - `.agents/skills/annotation-filling/docs/incorrect-examples/algorithm-mirror.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`

Reference examples read:
- `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c`
- `QCP_examples/QCP_demos_LLM/ptr_array2_def.h`
- `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `QCP_examples/LLM_bench/Engineering/string/strcpy.c`

Validation:
- `cc -fsyntax-only ../mid/humaneval/p001_separate_paren_groups.c -IQCP_examples/QCP_demos_LLM`: passed.
- `coqc ../mid/humaneval/p001_separate_paren_groups.v`: passed.
- `../output/contract_20260718_110421c_p001_separate_paren_groups/logs/contract_include_gate.log`: passed.
- `../output/contract_20260718_110421c_p001_separate_paren_groups/logs/contract_annotation_gate.log`: passed.
- `check_spec_wellformed`: could not be rerun in this shell because the command is not available on `PATH`.

Historical retry failures retained for audit:
- Attempt 1 failed on unsupported `<...>` includes.
- Attempt 2 failed on unresolved quoted `stddef.h`.
- Attempts 3 through 6 failed on unsupported struct-return postcondition variants.

Current blocker:
- The contract source has been rewritten to remove the known parser blocker, but I could not execute the official QCP wellformed gate in this shell.
- This run should not be treated as fully complete until `check_spec_wellformed ../mid/humaneval/p001_separate_paren_groups.c` is rerun in an environment where that command is installed.
