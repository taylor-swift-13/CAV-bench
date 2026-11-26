# MBPP 527 Get Pairs Count

## Problem

Write a function to find all pairs in an integer array whose sum is equal to a given number.

## Signature

- Python: `get_pairs_count(arr: List[int], n: int, sum: int) -> int`
- C entrypoint: `mbpp_527_get_pairs_count`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert get_pairs_count([1, 5, 7, -1, 5], 5, 6) == 3`
- `assert get_pairs_count([1, 5, 7, -1], 4, 6) == 2`
- `assert get_pairs_count([1, 1, 1, 1], 4, 2) == 6`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 527.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def get_pairs_count(arr, n, sum):
    count = 0 
    for i in range(0, n):
        for j in range(i + 1, n):
            if arr[i] + arr[j] == sum:
                count += 1
    return count
```

## Reference Implementation

```c
int mbpp_527_get_pairs_count(int *arr, int arr_size, int n, int sum) {
    int count = 0;
    int i;
    for (i = 0; i < n; i++) {
        int j;
        for (j = (i + 1); j < n; j++) {
            if (((arr[i] + arr[j]) == sum)) {
                count += 1;
            }
        }
    }
    return count;
}
```
