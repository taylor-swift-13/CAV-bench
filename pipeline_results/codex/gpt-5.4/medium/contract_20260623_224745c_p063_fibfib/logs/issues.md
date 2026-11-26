# Contract Issues

- Previous attempt used `is_fibfib(n, __return)` as a relation-style contract. This retry rewrote the contract to the direct mathematical effect `__return == fibfib(n)` and kept the companion `.v` definition-only.
- RTE/UB audit: the precondition `0 <= n && n <= 38` is required so every loop iteration stays within the defined sequence domain and every `int` addition in `next = a + b + c` remains within signed 32-bit range. The largest returned value under the contract is `fibfib(38) = 2082876103`, which is below `INT_MAX`.
- Local gate status:
  - `coqc ../mid/humaneval/p063_fibfib.v`: passed
  - definition-only audit for `../mid/humaneval/p063_fibfib.v`: passed
  - contract-shape audit (`Inv` / `Assert` / `which implies` / `where` absent from `../mid/humaneval/p063_fibfib.c`): passed
  - bare-include audit for `../mid/humaneval/p063_fibfib.c`: passed
  - cleanup of local `coqc` byproducts: passed
  - `check_spec_wellformed`: blocked; no runnable command was available in `PATH` during this retry
