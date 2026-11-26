RTE/UB audit:
- Required `0 <= numbers_size < INT_MAX` so the loop index `i` and `++i` stay within signed-int range.
- Required `out_size == numbers_size` so every write `out[i]` for `0 <= i < numbers_size` is within the allocated output buffer.
- Required `Zlength(numbers_lv) == numbers_size` with `IntArray::full(numbers, numbers_size, numbers_lv)` so every read `numbers[i]` is in bounds.
- Used `IntArray::undef_full(out, out_size)` for the pre-allocated output buffer because the function overwrites every output cell and does not read prior `out` contents.
- The separation conjunction between `numbers` and `out` makes the contract require disjoint buffers; this is stronger than plain C alias permissiveness but matches the intended “pre-allocated output array” usage and keeps the contract verification-friendly.

Gate results:
- `check_spec_wellformed`: not run. The command is not available in the current shell `PATH` (`check_spec_wellformed: command not found`).
- Companion `.v`: not needed. The function contract states the mathematical effect directly and does not introduce external Rocq predicates.

No further issues encountered.
