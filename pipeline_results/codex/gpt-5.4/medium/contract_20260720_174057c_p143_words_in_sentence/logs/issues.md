Contract notes and gate audit:

- The raw prompt says the sentence "contains only letters" but the problem statement and examples require spaces between words. The contract models input bytes as ASCII letters or the space character `32`.
- The implementation allocates `n + 2` bytes for the output and may leave a suffix beyond the terminating `0` uninitialized. The postcondition therefore returns the constructed C string plus `CharArray::undef_seg` for the remaining allocated suffix.
- `coqc ../mid/humaneval/p143_words_in_sentence.v` initially failed because `split_sentence_words` was not structurally recursive. The companion `.v` was revised to use fuel-bounded recursive definitions and then compiled successfully.
- `check_spec_wellformed` could not be executed in this environment because the command is not installed.
