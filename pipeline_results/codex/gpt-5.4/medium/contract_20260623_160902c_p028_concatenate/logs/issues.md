RTE/UB audit:
- Required `0 <= strings_size < INT_MAX`, `Zlength(strs) == strings_size`, and `Zlength(concat_strings(strs)) < INT_MAX` so the loop counters, `total`, and `k` stay within signed-int range.
- Modeled each input as a NUL-terminated string with no interior zero bytes via `StringPool`, so all `strlen` calls and byte-copy reads stay in-bounds until the terminator.

Verification-friendly rewrites:
- Replaced the raw `malloc` call with a contract stub `malloc_char_array` that preserves the intended allocation behavior for a char buffer.
- Replaced `memcpy` with an equivalent byte-copy loop to keep the contract surface minimal and avoid introducing an extra memory-copy stub at contract stage.
- Copied the standard `common` / array `.strategies` files from `QCP_examples/QCP_demos_LLM/` into `../mid/humaneval/` because the existing task-local headers there include them directly and the gate runner could not open them otherwise.

Gate status:
- `coqc $(cat _CoqProject) ../mid/humaneval/p028_concatenate.v`: passed.
- `check_spec_wellformed`: command not available in PATH in this environment.
- Direct `./linux-binary/symexec` is not a substitute for that gate here; it enters full symbolic execution and predictably stops on the first unannotated call-site obligation instead of reporting contract wellformedness only.
