RTE/UB audit:
- Added `1 <= extensions_size` so `extensions[0]` is always valid and the task stays aligned with the problem's intended non-empty extension list.
- Required every candidate extension to satisfy `string_length(class_str) + string_length(ext) + 2 < INT_MAX` to rule out integer overflow in `n1 + n2 + 2`, allocation size, and output indexing.
- Required `all_ascii` for `class_name` and every extension so bytewise `memcpy` contracts can be instantiated directly on copied prefixes.

Implementation adjustment:
- Replaced the reference initialization `strongest = ""` / `max = -1000` with initialization from `extensions[0]` plus a first-score pass. This preserves the problem semantics and removes the hidden assumption that all extension strengths are at least `-1000`.

Gate notes:
- `check_spec_wellformed` is not on the current PATH, so I could not invoke that gate directly from the shell.
