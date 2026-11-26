# Contract Issues

## Environment / Docs

- The required QCP docs under `.agents/skills/annotation-checking/docs/` and `.agents/skills/annotation-filling/docs/` do not exist in this checkout, so they could not be read from the mandated relative paths.

## Contract rewrite

- Replaced the missing/failed mid artifact with a fresh `mid/humaneval/p001_separate_paren_groups.c`.
- Kept only function-level `Require` / `Ensure` annotations in mid C. There are no `Inv`, `Assert`, `which implies`, or `where` annotations.
- Added a definition-only companion `mid/humaneval/p001_separate_paren_groups.v` for the parenthesis-group semantic predicates.

## Gate attempts

- `coqc ../mid/humaneval/p001_separate_paren_groups.v` passed.
- The literal `check_spec_wellformed` command is not available on `PATH` in this environment.
- The available frontend binary is `linux-binary/symexec`. Used as a fallback parser/proxy with `-IQCP_examples/QCP_demos_LLM --input-file ../mid/humaneval/p001_separate_paren_groups.c --no-coq-gen -s 0`.
- That frontend gets past the original include/annotation failures, but it is not a pure wellformed checker: it proceeds into symbolic execution, then fails on external-library/spec assumptions for the C runtime calls and on the toolchain's limited support for expressing heap ownership through struct-valued returns.

## RTE / UB audit

- Input contract excludes embedded zero bytes in the first `n` characters of `paren_string`.
- Input contract bounds `n <= 1073741822` to avoid signed overflow in `n + 1` and to keep the implementation's integer size arithmetic within range.
- The contract currently does not encode allocator-failure behavior; the C implementation still preserves the original failure branches.
