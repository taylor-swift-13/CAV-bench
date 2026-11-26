RTE/UB audit:
- The function contract keeps `0 <= n < INT_MAX`, `Zlength(chars) == n`, and the required non-NUL payload-character side condition for `CharArray::full(paren_string, n + 1, app(chars, cons(0, nil)))`.
- `SeparateParenInput(chars)` constrains the logical input to space/paren characters whose paren-only projection is already a nonempty list of balanced groups, so `group_count > 0`, `malloc_cstring_array_slots(group_count)` respects its precondition, and the extraction loops never rely on malformed nesting.
- The two-pass implementation only increments signed loop counters within the `n < INT_MAX` bound, and each allocated group buffer has length `group_len + 1`, where `group_len` counts only parentheses copied into that buffer.

Verification-friendly rewrites:
- Kept the exact-size two-pass scan from attempt 1 instead of the reference `realloc` workflow, because it stays closer to standard QCP array/string proof patterns.
- Replaced the unsupported by-value `StringArray` return with an `out`-parameter `StringArray *out`. This preserves the observable result shape while avoiding the QCP parser failure `Cannot take the address of an rvalue` that was triggered at the function-body entry of the struct-returning version.
- Kept allocator behavior abstracted behind spec-only helpers `malloc_char_buffer` and `malloc_cstring_array_slots`.

Gate notes:
- `gcc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p001_separate_paren_groups.c`: pass
- `coqc $(cat _CoqProject) -R ../mid SimpleC.EE ../mid/humaneval/p001_separate_paren_groups.v`: pass
- Definition-only scan on `../mid/humaneval/p001_separate_paren_groups.v`: pass
- Verify-stage annotation scan on `../mid/humaneval/p001_separate_paren_groups.c` (`Assert` / `Inv` / `which implies` / `where`): pass
- Exact `check_spec_wellformed`: not runnable locally because no such command or equivalent callable tool was available in this environment, and the task disallowed inspecting `../scripts/` for repo-local wrappers.

Status:
- The concrete parser incompatibility reported by the retry log was addressed by removing the by-value struct return.
- The final QCP wellformed gate still needs to be executed by the upstream runner environment that provides `check_spec_wellformed`.
