Issue 1: Unsafe precondition admits signed-overflow inputs.

- Location: `original/p060_sum_to_n.c:8`, `original/p060_sum_to_n.c:13`
- Why it fails: the contract allows `n <= 65535`, but the implementation computes `n * (n + 1)` before dividing by `2`. For 32-bit signed `int`, values such as `n = 65535` make the multiplication overflow, so the function body has undefined behavior on inputs that the precondition declares legal.
- Spec-quality impact: this violates the required execution-fact / integer-safety part of the function spec. The mathematical postcondition is not sound over the stated input domain.

Issue 2: Soundness fails on part of the admitted domain.

- Location: `original/p060_sum_to_n.c:8-10`, `original/p060_sum_to_n.c:13`
- Why it fails: because some admitted inputs trigger undefined behavior, the postcondition `__return == n * (n + 1) / 2` does not describe the actual C behavior for the full stated domain.
