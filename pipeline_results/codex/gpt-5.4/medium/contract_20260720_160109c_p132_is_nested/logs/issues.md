Gate environment note:
- `check_spec_wellformed` is not available on `PATH` in this environment.
- Direct invocation of `linux-binary/StrategyCheck` via `/lib64/ld-linux-x86-64.so.2` does not reproduce the contract gate wrapper: it attempts to parse both `p132_is_nested.c` and the existing reference file `../mid/humaneval/p118_get_closest_vowel.c` as strategy files and fails before reaching spec checking.

Other observations:
- `coqc $(cat _CoqProject) ../mid/humaneval/p132_is_nested.v` succeeded.
- `gcc -fsyntax-only -I../mid/humaneval ../mid/humaneval/p132_is_nested.c` succeeded with only the expected warning that the task-local `strlen` stub conflicts with the C library builtin signature.
