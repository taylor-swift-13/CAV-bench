- Verification-friendly rewrite: replaced the original struct-by-value + internal allocation API with
  `int p111_histogram(char *test, char *keys, int *values)`.
  Reason: the local QCP parser rejects postconditions that project fields from a struct return value.
  The rewritten interface preserves the mathematical result:
  `keys[0..size)` and `values[0..size)` encode exactly the max-frequency letter/count pairs, and the function returns `size`.
