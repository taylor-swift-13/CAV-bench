# Issues

## Resolved

- Added the missing loop invariant for `p089_encrypt`, tracking the written output prefix, unwritten output suffix, input preservation, prefix `problem_89_spec`, `encrypt_char` correspondence, and nonzero output prefix.
- Fixed generated-goal compile failure: `ascii_range` was not in scope. The C import annotation now imports `string_bridge p089_encrypt` and reopens `string_scope` after `p089_encrypt` opens `char_scope`.
- Discharged six manual witnesses in `p089_encrypt_proof_manual.v`: three arithmetic safety VCs, loop initialization, loop step, and return.

## Verification

- Formal symexec completed to the end.
- Dependency-ordered Coq compilation passed for `deps/string_bridge.v`, `deps/p089_encrypt.v`, `p089_encrypt_goal.v`, `p089_encrypt_proof_auto.v`, `p089_encrypt_proof_manual.v`, and `p089_encrypt_goal_check.v`.
- `p089_encrypt_proof_manual.v` contains only the six witness lemmas and no unfinished proof marker or extra assumption declaration.

## Cleanup

- Removed case-owned `.tmp` scratch artifacts and Coq `.aux` files.
- Runtime-managed `logs/.tmp` entries were recreated by the execution environment and remained busy on the final delete attempt; no case proof or probe artifacts were written there.
