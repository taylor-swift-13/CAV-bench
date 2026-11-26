No issues encountered.

RTE/UB audit:
- Excluded `a == INT_MIN` and `b == INT_MIN` in the precondition because negating `INT_MIN` would overflow in C.
- `ua % 10` and `ub % 10` are each in `[0, 9]`, so the final product is in `[0, 81]` and cannot overflow `int`.
