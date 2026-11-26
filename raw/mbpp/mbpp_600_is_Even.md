# MBPP 600 Is Even

## Problem

Write a python function to check whether the given number is even or not using bitwise operator.

## Signature

- Python: `is_Even(n: int) -> bool`
- C entrypoint: `mbpp_600_is_Even`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert is_Even(1) == False`
- `assert is_Even(2) == True`
- `assert is_Even(3) == False`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 600.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def is_Even(n) : 
    if (n^1 == n+1) :
        return True; 
    else :
        return False;
```

## Reference Implementation

```c
int mbpp_600_is_Even(int n) {
    if (((n ^ 1) == (n + 1))) {
        return 1;
    } else {
        return 0;
    }
}
```
