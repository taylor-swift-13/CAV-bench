# Issues

- RTE/UB audit: the raw reference guard `i * i <= n` can overflow signed `int` for large positive inputs. The contract output rewrites the loop guard to `i <= n / i`, which is equivalent for `n >= 2` and removes that overflow risk.
- Domain decision: the contract requires `2 <= n`. For `n = 1`, the problem statement "largest divisor smaller than `n`" has no valid answer, while the reference implementation returns `1`; this contract follows the intended proper-divisor problem and excludes that ambiguous input.
- No companion `../mid/humaneval/p024_largest_divisor.v` was needed because the function contract states the mathematical effect inline.
- Runner gap: `check_spec_wellformed` was not callable in the current shell (`command not found`), so only a plain C syntax gate could be executed locally.
