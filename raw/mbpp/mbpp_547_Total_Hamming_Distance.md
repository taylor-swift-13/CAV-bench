# MBPP 547 Total Hamming Distance

## Problem

Write a python function to find the sum of hamming distances of all consecutive numbers from o to n.

## Signature

- Python: `Total_Hamming_Distance(n: int) -> int`
- C entrypoint: `mbpp_547_Total_Hamming_Distance`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert Total_Hamming_Distance(4) == 7`
- `assert Total_Hamming_Distance(2) == 3`
- `assert Total_Hamming_Distance(5) == 8`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 547.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def Total_Hamming_Distance(n):   
    i = 1
    sum = 0
    while (n // i > 0):  
        sum = sum + n // i  
        i = i * 2     
    return sum
```

## Reference Implementation

```c
int mbpp_547_Total_Hamming_Distance(int n) {
    int i = 1;
    int sum = 0;
    while (((n / i) > 0)) {
        sum = (sum + (n / i));
        i = (i * 2);
    }
    return sum;
}
```
