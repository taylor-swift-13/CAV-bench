RTE/UB audit:
- Rewrote the DP implementation to an equivalent closed-form count based on residues of `i * i - i + 1` modulo `3`. This preserves the problem semantics and removes the need to verify local 2D scratch arrays.
- `0 <= n <= 1004` is required to match the original implementation's fixed local array bounds (`a[1005]`, `sum[1005][3]`, `sum2[1005][3]`) and also keeps all rewritten integer arithmetic within `int` range.
- Under that bound, `n + 1`, the intermediate products in both `choose3` terms, and the final result all stay within `INT_MAX`.

Gate notes:
- `check_spec_wellformed` is not available in the current shell `PATH`, so that runner gate could not be executed from this environment.
