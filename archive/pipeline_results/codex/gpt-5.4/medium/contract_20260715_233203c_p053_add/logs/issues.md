RTE/UB audit:
- Signed overflow is the only relevant UB for this function. The precondition requires `INT_MIN <= x + y && x + y <= INT_MAX`, which is sufficient for `return x + y;`.

Environment notes:
- The contract-stage runner gate `check_spec_wellformed` is not available on `PATH` in this environment, so the official QCP well-formedness check could not be executed here.

No contract-spec issues encountered.
