# Contract Issues

- RTE/UB audit: restricted the contract domain to `1 <= n <= 8`. This preserves the problem's positive-input requirement and excludes every signed-overflow risk in the loop: `fact = fact * i` and `bfact = bfact * fact` both stay within signed `long long` for all iterations up to `n = 8`, while `n = 9` would overflow the final product.
- No pointer, array, division, shift, aliasing, or nullability hazards are present in this function.
