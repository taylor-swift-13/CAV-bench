# MBPP 555 Difference

## Problem

Write a python function to find the difference between sum of cubes of first n natural numbers and the sum of first n natural numbers.

## Signature

- Python: `difference(n: int) -> int`
- C entrypoint: `mbpp_555_difference`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert difference(3) == 30`
- `assert difference(5) == 210`
- `assert difference(2) == 6`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 555.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def difference(n) :  
    S = (n*(n + 1))//2;  
    res = S*(S-1);  
    return res;
```

## Reference Implementation

```c
int mbpp_555_difference(int n) {
    int S = ((n * (n + 1)) / 2);
    int res = (S * (S - 1));
    return res;
}
```
