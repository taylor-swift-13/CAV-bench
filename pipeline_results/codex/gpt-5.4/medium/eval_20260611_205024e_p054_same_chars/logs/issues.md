1. `Precondition strength` fails at `../mid/humaneval/p054_same_chars.c:45-46`.
   The contract requires
   `CharArray::full(s0, n0 + 1, app(l0, cons(0, nil))) * CharArray::full(s1, n1 + 1, app(l1, cons(0, nil)))`,
   so `s0` and `s1` must be disjoint. The implementation only reads both strings, so legal cases such as `s0 == s1` or other overlapping read-only strings are semantically well-defined and should not be excluded by the function contract.
