# MBPP 564 Count Pairs

## Problem

Write a python function to count unequal element pairs from the given array.

## Signature

- Python: `count_Pairs(arr: List[int], n: int) -> int`
- C entrypoint: `mbpp_564_count_Pairs`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert count_Pairs([1,2,1],3) == 2`
- `assert count_Pairs([1,1,1,1],4) == 0`
- `assert count_Pairs([1,2,3,4,5],5) == 10`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 564.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def count_Pairs(arr,n): 
    cnt = 0; 
    for i in range(n): 
        for j in range(i + 1,n): 
            if (arr[i] != arr[j]): 
                cnt += 1; 
    return cnt;
```

## Reference Implementation

```c
int mbpp_564_count_Pairs(int *arr, int arr_size, int n) {
    int cnt = 0;
    int i;
    for (i = 0; i < n; i++) {
        int j;
        for (j = (i + 1); j < n; j++) {
            if ((arr[i] != arr[j])) {
                cnt += 1;
            }
        }
    }
    return cnt;
}
```
