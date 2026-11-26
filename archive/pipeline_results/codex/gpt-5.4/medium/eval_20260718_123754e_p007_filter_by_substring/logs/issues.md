1. Companion doc input issue: the required QCP doc `.agents/skills/annotation-filling/docs/predicate-first-annotation.md` was not present at that exact path, so this eval used `../skills/eval/SKILL.md`, `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`, `../mid/humaneval/p007_filter_by_substring.c`, and `../mid/humaneval/p007_filter_by_substring.v` as the available sources.

2. Missing return-value semantics in the function contract: the postcondition of `p007_filter_by_substring` only re-establishes
   `CharPtrArray2::full(strings, strings_size, rows) * store_string(substring, needle)` and existentially states
   `exists (filtered_rows : list (list Z)), FilterBySubstringRows(rows, needle, filtered_rows)`.
   It never constrains the returned `StrArray` fields `out.data` or `out.size`, does not state ownership/resource facts for the allocated output array, and does not connect output entries to `filtered_rows`. This fails the spec-quality requirement that the contract state the mathematical effect and what the result represents.

3. Postcondition is too weak to characterize success and failure paths: the implementation has two materially different outcomes:
   returning `{ data = NULL, size = 0 }` on allocation failure, or returning an allocated array whose prefix contains exactly the matching input strings in order.
   The contract allows both, but also allows many additional behaviors because it says nothing about the return value on either path.

4. Companion predicate appears semantically misaligned with `strstr`: `ContainsSubstring` is defined as
   `exists prefix suffix, CStringBody row = prefix ++ needle ++ suffix`.
   `CStringBody row` removes the trailing NUL from a valid C string row, while the C-side precondition/resource for `substring` uses `valid_string(needle)` and `store_string(substring, needle)`, which normally model a NUL-terminated C string value.
   If `needle` includes its terminator, then the predicate is asking for the terminated needle to occur inside the unterminated body, which does not match the usual `strstr` behavior. This makes the logical characterization of filtering suspect even before considering the missing return-value constraints.

5. Parameter/result coverage is incomplete: the contract mentions `strings`, `strings_size`, `substring`, `rows`, and `needle`, but omits the semantic role of the returned aggregate and its allocated storage. For this function, the result object is the whole point of the API, so leaving it unconstrained is a critical completeness failure.
