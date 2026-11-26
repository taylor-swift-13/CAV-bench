1. Problem statement inconsistency:
   The constraint section says `1 <= nodes.length <= 10000`, but the examples and the required behavior explicitly allow the empty input `{} -> {}`. The contract follows the examples and permits `arr_size == 0`.

2. Official runner unavailable in the current shell:
   `check_spec_wellformed ../mid/humaneval/p068_pluck.c` failed with `command not found`.
   As a fallback, `gcc -fsyntax-only -I ../mid/humaneval ../mid/humaneval/p068_pluck.c` passed, and the file was manually checked to ensure it contains only function-level `Require` / `Ensure` contracts.
