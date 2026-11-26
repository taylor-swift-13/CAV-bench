# Contract Issues

## RTE/UB Audit

- Checked `p060_sum_to_n` for runtime-undefined behavior.
- The raw reference implementation `n * (n + 1) / 2` can overflow in the intermediate multiplication even when the mathematical sum still fits in `int`.
- Rewrote the body to a loop-equivalent implementation and required `0 <= n` together with `n * (n + 1) / 2 <= INT_MAX`; over this domain every loop prefix sum stays within `int`, so there is no signed-overflow UB.
- No other RTE/UB sources exist in this function: no pointers, arrays, division by zero, shifts, casts, or external calls.

## Gate Result

- Ran the local contract-stage syntax gate from `scripts/run_contract.py`.
- Result: include gate passed, no-verify-annotation gate passed, no `.v` file was needed, and `check_spec_wellformed` returned `well_formed` with symexec exit `1`.
