RTE/UB audit:
- Required a valid NUL-terminated character array with nonzero interior bytes so the `strlen` stub matches the memory model.
- Required `FruitDistributionInput(chars, apples, oranges)` so the input has exactly two decimal blocks and no other digits outside those blocks.
- Required `0 <= apples <= INT_MAX` and `0 <= oranges <= INT_MAX`; because decimal parsing is monotone on nonnegative digits, every intermediate `cur` value in `cur * 10 + digit` stays within `int` range when the final parsed value does.
- Required `INT_MIN <= total - apples <= INT_MAX` and `INT_MIN <= total - apples - oranges <= INT_MAX` to cover the left-associative return expression `((total - num1) - num2)`.

Gate results:
- `check_spec_wellformed ../mid/humaneval/p067_fruit_distribution.c` could not be executed in this environment: command not found.
- `coqc $(tr '\n' ' ' < _CoqProject) ../mid/humaneval/p067_fruit_distribution.v` passed.
- `cc -fsyntax-only -I../mid/humaneval ../mid/humaneval/p067_fruit_distribution.c` passed; the compiler emitted the expected warning that our stubbed `strlen` differs from the libc builtin signature.
