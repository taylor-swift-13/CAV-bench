# MBPP 549 Odd Num Sum

## Problem

Write a python function to find the sum of fifth power of first n odd natural numbers.

## Signature

- Python: `odd_Num_Sum(n: int) -> int`
- C entrypoint: `mbpp_549_odd_Num_Sum`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert odd_Num_Sum(1) == 1`
- `assert odd_Num_Sum(2) == 244`
- `assert odd_Num_Sum(3) == 3369`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 549.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def odd_Num_Sum(n) : 
    j = 0
    sm = 0
    for i in range(1,n+1) : 
        j = (2*i-1) 
        sm = sm + (j*j*j*j*j)     
    return sm
```

## Reference Implementation

```c
int mbpp_549_odd_Num_Sum(int n) {
    int j = 0;
    int sm = 0;
    int i;
    for (i = 1; i < (n + 1); i++) {
        j = ((2 * i) - 1);
        sm = (sm + ((((j * j) * j) * j) * j));
    }
    return sm;
}
```
