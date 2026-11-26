# Issues

- Annotation initially lacked loop invariants for the parser state and output prefix. Fixed by adding predicate-first loop/state annotations tracking `music_prefix_state`, `music_prefix_output`, output size, and `IntArray` initialized/undef split.
- The first formal compile of `deps/p017_parse_music.v` hit a duplicate bare `string_bridge.vo` load-path ambiguity from another staged CAV workspace. Re-running the exact final-check sequence after rebuilding the active dependency chain succeeded.
- Manual VCs required small parser-prefix helper lemmas. Proved and integrated helper lemmas into the case spec lib, then replaced all manual `Admitted` stubs with real witness proofs.

Final Result: Success
