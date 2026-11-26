Semantic issue:
- The raw problem statement says the empty-input case returns `None`, while the provided C reference snippet returns `""`. This contract-oriented C port uses `NULL` as the C encoding of `None`, so the mathematical postcondition matches the problem statement even though the sentinel differs from the snippet.

RTE/UB audit:
- The function requires `0 <= strings_size`.
- The function requires `strings_size == Zlength(ptrs) == Zlength(strs)`.
- `WellFormedStringList(strs)` enforces that each modeled input string has length `< INT_MAX` and contains no interior `0` bytes before the explicit terminator.
- Under those assumptions, the body only reads valid pointer-array elements and valid zero-terminated strings. There are no writes, divisions, shifts, or signed-overflow updates in the implemented loop.

Gate results:
- `coqc ../mid/humaneval/p012_longest.v`: passed after switching the companion file to a self-contained definition-only model, because the shell environment does not expose the expected `SimpleC`/`AUXLib` Coq loadpath.
- `check_spec_wellformed ../mid/humaneval/p012_longest.c`: could not be run because `check_spec_wellformed` is not available in `PATH` in this environment.
- `gcc -I QCP_examples/QCP_demos_LLM -fsyntax-only ../mid/humaneval/p012_longest.c`: passed. The only diagnostic is the expected warning about the explicit `strlen` stub conflicting with the compiler builtin signature.

Final status:
- Pending the official QCP `check_spec_wellformed` gate.
