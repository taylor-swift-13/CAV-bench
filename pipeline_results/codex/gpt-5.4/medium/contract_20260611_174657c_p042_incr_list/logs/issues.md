RTE/UB audit:
- Added `0 <= l_size && l_size < INT_MAX` so the loop index and allocation size stay within the stub contract.
- Added `(forall (i: Z), (0 <= i && i < l_size) => l0[i] < INT_MAX)` to rule out signed overflow in `l[i] + 1`.

Gate status:
- `check_spec_wellformed` command was not available in the current shell, so that gate could not be executed here.
- No companion `.v` was needed because the postcondition states the mathematical effect directly.
