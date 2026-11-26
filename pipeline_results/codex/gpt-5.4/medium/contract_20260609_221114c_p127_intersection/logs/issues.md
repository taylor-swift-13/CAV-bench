# Contract Issues

- RTE/UB audit: `interval1_size == 2`, `interval2_size == 2`, and the two `IntArray::full` resources make all four element reads in-bounds and exclude null/invalid array pointers.
- RTE/UB audit: `problem_127_pre(i1, i2)` enforces each interval's `start <= end`, and `interval_int_range` bounds every endpoint in `[-1000000000, 1000000000]`; therefore `inter2 - inter1` stays within signed `int` range, so computing `l` does not overflow.
- RTE/UB audit: under the same endpoint bound, any reachable `l` is at most `2000000000`, so every loop value satisfies `2 <= i <= 44721` before the guard `i * i <= l` is tested; this excludes signed-overflow UB in `i * i`, `i++`, and `l % i`.
- Gate result: `check_spec_wellformed` returned `well_formed` with symexec exit `1`, which is acceptable because symbolic execution started and the contract parsed successfully.
- Gate result: the companion `.v` is definition-only and `coqc` compiled `mid/humaneval/p127_intersection.v` successfully.
