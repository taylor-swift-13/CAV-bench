# MBPP 566 Sum Digits

## Problem

Write a function to get the sum of a non-negative integer.

## Signature

- Python: `sum_digits(n: int) -> int`
- C entrypoint: `mbpp_566_sum_digits`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert sum_digits(345)==12`
- `assert sum_digits(12)==3`
- `assert sum_digits(97)==16`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 566.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def sum_digits(n):
  if n == 0:
    return 0
  else:
    return n % 10 + sum_digits(int(n / 10))
```

## Reference Implementation

```c
int mbpp_566_sum_digits(int n) {
    if ((n == 0)) {
        return 0;
    } else {
        return ((n % 10) + mbpp_566_sum_digits(((int)((n / 10)))));
    }
}
```
