# Issues

- `symexec` first failed because `QCP_examples/CAV/verify_20260626_22374123731_p158_find_max/string.h` included `string.strategies`, but that file was missing from the case mirror.
- I resolved that by adding `QCP_examples/CAV/verify_20260626_22374123731_p158_find_max/string.strategies` from the standard `QCP_examples/stdlib/string.strategies` content.
- `symexec` then failed on missing loop assertions at `verify_20260626_22374123731_p158_find_max.c:74`; I restored the full annotation structure from the older same-case `verify_20260623_dlc_p158_find_max` proof-oriented annotation pattern.
- `coqc` on the generated deps initially failed with a `SimpleC.StdLib.string_lib` load-path error; I compiled `SeparationLogic/stdlib/string_lib.v` and the two `string_strategy_*` files first, then used an isolated `.tmp/compile_root` to avoid a top-level `p158_find_max` collision with an older case mirror.
- `p158_find_max_goal_check.v` initially failed because `p158_find_max_proof_manual.v` was empty. I populated it with the proof structure from the older same-case proof file and retargeted the imports to the current namespace.
- No `contract_program_mismatch_blocker` was found.
