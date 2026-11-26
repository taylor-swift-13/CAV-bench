RTE/UB audit:
- Replaced the raw reference's `abs(a)` use so the implementation remains defined for `a == INT_MIN`.
- Replaced the unbounded `i * i * i` loop with a bounded search over `0..1290`, which is the maximal non-overflowing cube root range for 32-bit `int`.
- The rewritten implementation preserves the intended mathematical behavior for all `int` inputs while avoiding signed-overflow UB.

Gate status:
- `check_spec_wellformed`: could not run because `check_spec_wellformed` is not available on `PATH` in this environment.
- Companion `.v`: not needed; the postcondition states the cube property directly.

No further issues encountered.
