RTE/UB audit:
- `strlen(S)` is safe under the string precondition: `CharArray::full(S, n + 1, app(s, cons(0, nil)))`, `Zlength(s) == n`, and all bytes in `s` are nonzero.
- The loop index is safe because `0 <= i < n` on each body iteration and `n < INT_MAX`.
- `S[i]` is in-bounds for each iteration because the loop only reads indices in `[0, n)`.
- `sum += 1` cannot overflow because the loop executes at most `n` times, `sum` starts at `0`, and `n < INT_MAX`.

Semantic note:
- The provided implementation counts a boredom only when a sentence start reaches the byte pattern `I` followed immediately by a space. A sentence that starts with `I` and is immediately followed by punctuation or string end is not counted by this code. The contract follows the implementation’s actual behavior via `bored_count`.
