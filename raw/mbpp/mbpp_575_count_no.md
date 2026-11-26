# MBPP 575 Count No

## Problem

Write a python function to find nth number in a sequence which is not a multiple of a given number.

## Signature

- Python: `count_no(A: int, N: int, L: int, R: int) -> int`
- C entrypoint: `mbpp_575_count_no`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert count_no(2,3,1,10) == 5`
- `assert count_no(3,6,4,20) == 11`
- `assert count_no(5,10,4,20) == 16`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 575.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def count_no (A,N,L,R): 
    count = 0
    for i in range (L,R + 1): 
        if (i % A != 0): 
            count += 1
        if (count == N): 
            break
    return (i)
```

## Reference Implementation

```c
int mbpp_575_count_no(int A, int N, int L, int R) {
    int count = 0;
    int i;
    for (i = L; i < (R + 1); i++) {
        if (((i % A) != 0)) {
            count += 1;
        }
        if ((count == N)) {
            break;
        }
    }
    return i;
}
```
