# Issues

## 1. Missing `string.strategies` in the case mirror

- Symptom: `symexec` failed immediately with `Fail to open the file .../string.strategies`.
- Root cause: the case-local `string.h` included `/*@ include strategies "string.strategies" */`, but the active case mirror did not stage that file.
- Fix: staged `QCP_examples/CAV/verify_20260626_19361428925_p029_filter_by_prefix/string.strategies` from the shared `QCP_examples/stdlib/string.strategies`.

## 2. `strncmp` precondition could not be derived

- Symptom: `symexec` failed at `cmp = strncmp(cur, prefix, plen);` with `Cannot derive the precondition of function strncmp`.
- Root cause: the C annotation was missing the predicate-first loop invariant and the row-binding assertion that connects `cur` to `Znth i rows nil` and exposes the row payload facts.
- Fix: ported the same-case annotation pattern from the older solved `verify_20260623_dlc_p029_filter_by_prefix` workspace, including:
  - the `where str = prefix_l` bridge for `plen`
  - the loop invariant
  - the pre- and post-`strings[i]` assertions
  - the `strncmp` `where` clause
  - the branch-join restoration assertion

## 3. Coq namespace mismatch for `SimpleC.StdLib`

- Symptom: the first `coqc` attempt for `deps/p029_filter_by_prefix.v` could not resolve `SimpleC.StdLib.string_lib`.
- Root cause: the compile command from the prompt did not expose the `stdlib` root that provides the `SimpleC.StdLib` namespace in this workspace.
- Fix: compiled with `-R stdlib SimpleC.StdLib` in addition to the prompt-specified load paths.
