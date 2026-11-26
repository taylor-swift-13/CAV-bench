# Issues

1. `../mid/humaneval/p001_separate_paren_groups.c:42` — `string_length(input) + 1 < INT_MAX` is stronger than the implementation's actual semantic/safety needs. The function stores `strlen(paren_string)` in `int input_len` and allocates only from per-group lengths, which are already bounded separately at lines 44-47. This extra global `+ 1 < INT_MAX` bound excludes some companion-spec-valid inputs, such as an all-space string of length `INT_MAX - 1`, even though the function would still return the empty result safely. This is a `Precondition strength` failure under the eval rubric.
