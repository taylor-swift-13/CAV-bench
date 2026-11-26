RTE/UB audit:
- Required `p123_get_odd_collatz_pre(n)` to guarantee a finite Collatz trace to `1`, every visited odd value stays at most `715827882` so `n * 3 + 1` does not overflow signed `int`, and the total number of odd outputs is at most `1024` so writes stay within the allocated buffer.
- `malloc_int_array_struct` and `malloc_int_array` are modeled as always returning non-null fresh storage per the provided stub contracts.

Implementation adjustment:
- Changed `sort_int_array(data, output_size, 1024, 1)` to `sort_int_array(data, 1024, output_size, 1)` so the call matches the helper contract shape while preserving the intended behavior of sorting the initialized prefix.

Pending gate status:
- `coqc ../mid/humaneval/p123_get_odd_collatz.v` passed.
- `check_spec_wellformed` is not available in the current environment PATH or the active opam bin directory, so the C contract well-formedness gate could not be executed here.
