# MBPP 517 Largest Pos

## Problem

Write a python function to find the largest postive number from the given list.

## Signature

- Python: `largest_pos(list1: List[int]) -> int`
- C entrypoint: `mbpp_517_largest_pos`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert largest_pos([1,2,3,4,-1]) == 4`
- `assert largest_pos([0,1,2,-5,-1,6]) == 6`
- `assert largest_pos([0,0,1,0]) == 1`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 517.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def largest_pos(list1): 
    max = list1[0] 
    for x in list1: 
        if x > max : 
             max = x  
    return max
```

## Reference Implementation

```c
int mbpp_517_largest_pos(int *list1, int list1_size) {
    int max = list1[0];
    int x;
    for (int __mbpp_i0 = 0; __mbpp_i0 < list1_size; __mbpp_i0++) {
        x = list1[__mbpp_i0];
        if ((x > max)) {
            max = x;
        }
    }
    return max;
}
```
