RTE/UB audit:
- Added `partial_sums_in_int_range(l)` to exclude signed overflow in `sum += numbers[i]`.
- Added `partial_products_in_int_range(l)` to exclude signed overflow in `product *= numbers[i]`.
- Added per-element int-range constraints to keep array contents within C `int` bounds.
- Kept `numbers_size >= 0` and `numbers_size < INT_MAX`; the loop performs only in-bounds reads under `Zlength(l) == numbers_size`.

Gate execution:
- `check_spec_wellformed` could not be run because the command was not present in `PATH`.
- `coqc ../mid/humaneval/p008_sum_product.v` was run and passed.

No other issues encountered.
