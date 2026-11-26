RTE/UB audit:
- Required both input strings to be valid fraction strings with nonzero bytes before the terminator, so the two parsing loops encounter `'/'` before `strlen` and never read past the buffer.
- Required parsed numerator/denominator values `a`, `b`, `c`, `d` to satisfy `<= INT_MAX`, which is enough to bound every decimal-prefix accumulator update in the loops.
- Required `a * c <= INT_MAX` and `b * d <= INT_MAX` to exclude signed overflow in `product_num` and `product_den`.
- `FractionString(..., _, den)` enforces positive denominators, so `b * d > 0` and the final modulo does not divide by zero.

No issues encountered.
