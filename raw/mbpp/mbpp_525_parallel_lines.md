# MBPP 525 Parallel Lines

## Problem

Write a python function to check whether two given lines are parallel or not.

## Signature

- Python: `parallel_lines(line1: List[int], line2: List[int]) -> bool`
- C entrypoint: `mbpp_525_parallel_lines`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert parallel_lines([2,3,4], [2,3,8]) == True`
- `assert parallel_lines([2,3,4], [4,-3,8]) == False`
- `assert parallel_lines([3,3],[5,5]) == True`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 525.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def parallel_lines(line1, line2):
  return line1[0]/line1[1] == line2[0]/line2[1]
```

## Reference Implementation

```c
int mbpp_525_parallel_lines(int *line1, int line1_size, int *line2, int line2_size) {
    return ((line1[0] / line1[1]) == (line2[0] / line2[1]));
}
```
