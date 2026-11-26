Precondition strength: Fail — The contract excludes `dict_size == INT_MAX` and `string_length payload == INT_MAX`, although those boundary inputs are still consistent with the problem statement and do not inherently overflow the loop counters in this implementation.

Precondition safety: Pass — `0 <= dict_size`, `rows_well_formed_95(rows, dict_size)`, and `CharPtrArray2::full(keys, dict_size, rows)` provide the array/string validity and integer bounds the C code needs.

Postcondition strength: Pass — `problem_95_spec_z` states the intended mathematical effect directly: the return value is `1` exactly when the map is non-empty and every key is entirely lowercase or entirely uppercase.

Soundness: Pass — On the admitted precondition domain, the implementation's early `return 0` paths correspond to `~ rows_have_uniform_case_z_95 rows`, and the final `return 1` corresponds to `rows_have_uniform_case_z_95 rows`.

Parameter coverage: Pass — `keys` is modeled by `CharPtrArray2::full`, `dict_size` is tied to the ghost list by `rows_well_formed_95`, and the result predicate depends on the full row collection.

Path coverage: Pass — The contract covers the empty-map path, invalid-character path, mixed-case path, and uniform-case success path through the `rows_have_uniform_case_z_95` / `~ rows_have_uniform_case_z_95` split.

Completeness: Fail — Because the precondition omits legal boundary cases at `INT_MAX`, the contract does not characterize the full problem domain described by the task statement.

Spec verdict: Buggy
Judge verdict: Fail
Final Result: Fail
