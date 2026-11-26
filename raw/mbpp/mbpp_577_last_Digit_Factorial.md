# MBPP 577 Last Digit Factorial

## Problem

Write a python function to find the last digit in factorial of a given number.

## Signature

- Python: `last_Digit_Factorial(n: int) -> int`
- C entrypoint: `mbpp_577_last_Digit_Factorial`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert last_Digit_Factorial(4) == 4`
- `assert last_Digit_Factorial(21) == 0`
- `assert last_Digit_Factorial(30) == 0`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 577.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def last_Digit_Factorial(n): 
    if (n == 0): return 1
    elif (n <= 2): return n  
    elif (n == 3): return 6
    elif (n == 4): return 4 
    else: 
      return 0
```

## Reference Implementation

```c
int mbpp_577_last_Digit_Factorial(int n) {
    if ((n == 0)) {
        return 1;
    } else {
        if ((n <= 2)) {
            return n;
        } else {
            if ((n == 3)) {
                return 6;
            } else {
                if ((n == 4)) {
                    return 4;
                } else {
                    return 0;
                }
            }
        }
    }
}
```
