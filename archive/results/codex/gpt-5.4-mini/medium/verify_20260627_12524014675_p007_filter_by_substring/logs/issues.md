## Issues

1. Symexec initially failed on the annotation syntax around `hit = strstr(cur, substring)` because the `where` clause was placed after the semicolon. Fixed by moving the `/*@ where ... */` clause onto the statement itself.
2. `coqc` on the generated goal file failed to resolve `Require Import p007_filter_by_substring` when compiled in the case directory. A sibling symlink `p007_filter_by_substring.v -> deps/p007_filter_by_substring.v` fixed the dependency lookup.
3. `coqc` on `p007_filter_by_substring_goal_check.v` failed to resolve the case-namespaced import path for `p007_filter_by_substring_proof_auto`. The source content compiled in a scratch copy, so I replaced the generated file with a repo-local symlink target `p007_filter_by_substring_goal_check_src.v` to keep the path self-contained.
4. Coq `.aux` files were produced during compilation and were removed during cleanup.

## Resolution Notes

- Current annotation matches the verified historical `filter_by_substring` proof pattern.
- Manual proof is a direct port of the historical proof script with the current case namespace.
- `proof_manual.v` contains no `Admitted` or extra `Axiom`.
- The generated goal/proof artifacts compile successfully after the path workaround.
