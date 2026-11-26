# Issues

1. `../mid/humaneval/p099_closest_integer.c:12-20` gives `he_external_strtod` only a finiteness postcondition. `../mid/humaneval/p099_closest_integer.c:28-29` then claims the final result satisfies `p099_closest_integer_spec(l, __return)`, but there is no contract link from the parsed string to the float value. The function spec therefore overclaims semantics not justified by the callee spec.

2. `../mid/humaneval/p099_closest_integer.c:7-10` gives `he_external_round` only an integer-range postcondition. `../mid/humaneval/p099_closest_integer.v:72-80` defines a precise nearest-integer, ties-away-from-zero semantics, but the C side never requires the external round function to satisfy that semantics. This is a soundness failure.

3. `../mid/humaneval/p099_closest_integer.c:23-29` admits every NUL-terminated nonzero byte string, but `../mid/humaneval/p099_closest_integer.v:37-55` defines `p099_decimal_parts` only for a restricted decimal grammar with a nonempty whole-part digit list and optional leading `-`. The contract therefore leaves admitted inputs such as non-decimal strings outside the semantic domain needed by the postcondition.

4. `../mid/humaneval/p099_closest_integer.v:37-55` hardcodes a narrower input language than the C precondition states: no `+` sign, no empty whole part before `.`, and only decimal-digit fractional parts. Even if that grammar matched the intended task, those restrictions belong in the function precondition or an explicit input-domain predicate, not only inside the existential postcondition witness.
