Corrected the raw reference implementation's use of `abs(numbers[i] - avg)`, which applies integer absolute value to a float expression and does not match the problem statement. Replaced it with an explicit float absolute-value branch so the C implementation matches mean absolute deviation over floating-point inputs.

RTE/UB audit:
- Required `0 < numbers_size` to avoid division by zero.
- Required `numbers_size <= 16777216` so the divisor can be represented by `Z_to_fp32(numbers_size)` in the companion spec.
- Required `FloatArray::full(numbers, numbers_size, l)` for valid readable array ownership.
- Captured float finiteness and intermediate-operation safety in `mad_safe_input`.

Gate status:
- `coqc` for the companion `.v` passed when invoked with the repository `_CoqProject` loadpath mappings.
- `check_spec_wellformed` is not available on `PATH` here, so the standard contract runner gate could not be executed yet.
