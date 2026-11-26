1. Verification-friendly rewrite applied inside `../mid/humaneval/p158_find_max.c`.
   - Replaced the reference fallback `max = ""` with `max = words[0]` and tightened the contract domain to `0 < words_size`.
   - Cached `words[i]` in `word`, cached `strlen(word)` in `len`, and changed the inner index from `size_t` to `int`.
   - Rationale: the raw problem statement defines an argmax over words and does not specify empty-input behavior; on the non-empty task domain this preserves returned string-value semantics while avoiding an otherwise unnecessary global string-literal resource in the contract.

2. RTE/UB audit for the accepted contract domain.
   - `0 < words_size && words_size < INT_MAX` prevents outer-loop overflow and makes `words[0]` valid.
   - `Zlength(ptrs) == words_size` and `PtrArray::full(words, words_size, ptrs)` provide a full pointer array for `words[i]`.
   - `string_cells_158(ptrs, strs)` gives ownership of every zero-terminated input string via `store_string`.
   - `(forall k, 0 <= k < words_size => valid_string(Znth(k, strs, nil)) && string_length(Znth(k, strs, nil)) < INT_MAX)` makes `strlen`/`strcmp` calls stay within the declared stub domains and keeps `int len`/`int j` safe.
   - `(unsigned char)word[j]` bounds `seen[ch]` to `[0, 255]`; `unique` and `maxu` stay in `[0, 256]`, so no signed overflow occurs.

3. Gate status.
   - `coqc` for `../mid/humaneval/p158_find_max.v` passed when compiled with the same loadpath mapping as `SeparationLogic/_CoqProject` plus `-Q ../../mid/humaneval ''`.
   - `gcc -fno-builtin -fsyntax-only -I../mid/humaneval ../mid/humaneval/p158_find_max.c` passed cleanly.
   - `gcc -fsyntax-only -I../mid/humaneval ../mid/humaneval/p158_find_max.c` also passed, with expected warnings because the shared humaneval `string.h` intentionally declares verification stubs with libc-like names and simplified signatures.
   - `check_spec_wellformed` could not be run in this environment: it is not available via `PATH`, `whereis`, or the current `opam` switch.
