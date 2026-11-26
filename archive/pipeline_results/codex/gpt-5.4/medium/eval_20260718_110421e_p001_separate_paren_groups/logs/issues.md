## Issues

1. `Postcondition strength` fails at `../mid/humaneval/p001_separate_paren_groups.c:27-33`. The contract only guarantees `RowsPrefix(rows, full_rows)`, and `RowsPrefix` is defined in `../mid/humaneval/p001_separate_paren_groups.v:37-38` as existence of a suffix such that `full = prefix ++ suffix`. This permits any prefix of the mathematically correct answer, including the empty list.
2. `Soundness` fails at `../mid/humaneval/p001_separate_paren_groups.c:27-33` for the same reason. A result that omits one or more valid groups still satisfies the postcondition, so the contract accepts outputs that do not implement the intended full separation behavior.
3. `Path coverage` fails at `../mid/humaneval/p001_separate_paren_groups.c:63-66`, `83-86`, `92-95`, and `107-109`. The spec does not distinguish allocation-failure early returns from the normal full-scan return; all paths are allowed to return only a prefix, so the successful path is not semantically characterized strongly enough.
4. `Completeness` fails at `../mid/humaneval/p001_separate_paren_groups.c:27-33`. The QCP spec-quality rule requires the contract to state what the result means mathematically. Here it does not require the returned rows to equal the full decomposition described by `SeparatedParenGroups`.

