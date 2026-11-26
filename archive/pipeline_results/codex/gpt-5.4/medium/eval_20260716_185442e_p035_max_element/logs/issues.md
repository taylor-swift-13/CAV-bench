## Issues

1. `../mid/humaneval/p035_max_element.c`
   The `Ensure` clause is too weak for `p035_max_element`. It only states that `__return` equals some element of `xs`, but does not state that `__return` is greater than or equal to every element of `xs`, so it does not characterize the mathematical effect of computing a maximum.

2. `../mid/humaneval/p035_max_element.c`
   The implementation initializes `max` to `-10000.0f` and the precondition imposes no lower bound on array elements. For a legal input such as a nonempty array whose elements are all `< -10000.0f`, the function returns `-10000.0f`, which is not an element of `xs`. This violates the stated postcondition and makes the spec/implementation pair unsound on the admitted input domain.

3. `../mid/humaneval/p035_max_element.c`
   Because the contract never constrains the returned element to be a greatest element, many non-maximum-returning implementations would still satisfy the spec on some paths. Under the QCP spec-quality rules, this is an incomplete behavioral characterization rather than a full mathematical spec.
