1. `Postcondition strength` / `Soundness` / `Completeness` fail at `../mid/humaneval/p091_is_bored.c:24`.
The function contract states only `__return == bored_count(s)`, so the whole behavioral meaning is pushed into the external Coq symbol `bored_count`.

2. The companion definition is an algorithm mirror, not a predicate-first mathematical characterization.
At `../mid/humaneval/p091_is_bored.v:16-36`, `bored_count` is defined by the recursive scanner `bored_count_from` with control-state `at_start`, byte tests for `'.'`, `'?'`, `'!'`, `'I'`, and a one-step `next_is_space` check. Under the QCP spec-quality rules, this is a replay of the implementation strategy, not an abstract statement of the target behavior.

3. Missing mathematical effect statement.
The visible spec never states, in property form, which sentence positions count as "bored" occurrences, why exactly a counted occurrence is valid, or why all valid occurrences are counted. The current companion `.v` explains how to scan, not what set of positions is being counted.
