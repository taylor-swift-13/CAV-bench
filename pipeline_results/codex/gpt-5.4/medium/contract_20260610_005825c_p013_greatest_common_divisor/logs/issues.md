# Contract Issues

- RTE/UB audit: the contract requires `0 < a` and `0 < b`, which rules out division by zero at `a % b`, avoids the signed-overflow case `INT_MIN % -1`, and keeps the implementation within the intended positive-integer domain of the greatest-common-divisor problem.
- Contract design note: no companion `.v` file was needed because the postcondition states the mathematical gcd property directly in the C contract.
- Gate result: `check_spec_wellformed` returned `well_formed` with symexec exit `1`, which is acceptable because symbolic execution started and the contract parsed successfully.
