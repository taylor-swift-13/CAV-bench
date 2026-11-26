## Issues

- `symexec` initially failed at the `strlen(s)` call because the call-site instantiation for `With l n` was not explicit. Fixed by adding `/*@ where l = l, n = len */`.
- `goal.v` initially failed to compile because `ascii_range` was referenced without importing `string_bridge`. Fixed by adding `/*@ Import Coq Require Import string_bridge */` to the staged C file and rerunning `symexec`.
- Loop memory-read obligations around `s[i + 2]` / `s[i - 1]` required explicit loop invariants and branch-local assertions over `out` prefix contents, `undef_seg` suffix ownership, and index bounds. Added those annotations and reran `symexec`.

Final Result: Success
