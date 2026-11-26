# Contract Issues

- RTE/UB audit: the contract requires `1 < n < 2147395600`. This keeps every evaluated loop guard multiplication `i * i` within signed-`int` range because the largest evaluated product is `46340 * 46340 = 2147395600`, which is compared against a strictly smaller `n`. It also guarantees `i >= 2`, so every `% i` and `/ i` is defined, and `n` remains positive throughout the loop.
- Gate result: `check_spec_wellformed` returned `well_formed` with symexec exit `1`, which is acceptable because symbolic execution started and the contract parsed successfully.
- Companion `.v`: not created, because the postcondition is expressed directly in the C contract and needs no task-local Coq definitions.
