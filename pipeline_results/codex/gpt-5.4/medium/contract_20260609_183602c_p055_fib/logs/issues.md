RTE/UB audit:
- Restricted the contract to `1 <= n <= 46` so the loop counter stays within `int` range and every computed Fibonacci value fits in signed 32-bit `int`.
- No pointer, array, division, shift, or aliasing hazards are present in this function.

No issues encountered.
