# MBPP 511 Find Min Sum

## Problem

Write a python function to find minimum sum of factors of a given number.

## Signature

- Python: `find_Min_Sum(num: int) -> int`
- C entrypoint: `mbpp_511_find_Min_Sum`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert find_Min_Sum(12) == 7`
- `assert find_Min_Sum(105) == 15`
- `assert find_Min_Sum(2) == 2`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 511.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def find_Min_Sum(num): 
    sum = 0
    i = 2
    while(i * i <= num): 
        while(num % i == 0): 
            sum += i 
            num /= i 
        i += 1
    sum += num 
    return sum
```

## Reference Implementation

```c
int mbpp_511_find_Min_Sum(int num) {
    int sum = 0;
    int i = 2;
    while (((i * i) <= num)) {
        while (((num % i) == 0)) {
            sum += i;
            num /= i;
        }
        i += 1;
    }
    sum += num;
    return sum;
}
```
