# Issues

- RTE/UB audit: the reference implementation evaluates `a % b` on every loop iteration, so the contract excludes `b == 0` and more generally restricts both inputs to strict positive integers.
- RTE/UB audit: negative inputs are excluded because the loop can otherwise return a negative divisor and no longer matches the intended greatest-common-divisor semantics from the prompt.
- RTE/UB audit: the strict-positive precondition also avoids the signed-overflow corner case `INT_MIN % -1`.
- Gate limitation: `opam exec --switch qcp-8.20 -- check_spec_wellformed ../mid/humaneval/p013_greatest_common_divisor.c` failed with `Command not found 'check_spec_wellformed'`, so that runner gate could not be executed here.
