No issues encountered.

RTE/UB audit:
- The implementation is only free of signed-overflow UB when `n <= 10`.
- For `n <= 0`, the function returns before the loop.
- For `n == 1`, the function returns before any multiplication.
- For `2 <= n <= 10`, every multiplication by `10` stays within 32-bit signed `int`; the largest result is `1800000000` at `n == 10`.
