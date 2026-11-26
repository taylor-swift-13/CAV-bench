# MBPP 576 Is Sub Array

## Problem

Write a python function to check whether an array is subarray of another or not.

## Signature

- Python: `is_Sub_Array(A: List[int], B: List[int], n: int, m: int) -> bool`
- C entrypoint: `mbpp_576_is_Sub_Array`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert is_Sub_Array([1,4,3,5],[1,2],4,2) == False`
- `assert is_Sub_Array([1,2,1],[1,2,1],3,3) == True`
- `assert is_Sub_Array([1,0,2,2],[2,2,0],4,3) ==False`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 576.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def is_Sub_Array(A,B,n,m): 
    i = 0; j = 0; 
    while (i < n and j < m):  
        if (A[i] == B[j]): 
            i += 1; 
            j += 1; 
            if (j == m): 
                return True;  
        else: 
            i = i - j + 1; 
            j = 0;       
    return False;
```

## Reference Implementation

```c
int mbpp_576_is_Sub_Array(int *A, int A_size, int *B, int B_size, int n, int m) {
    int i = 0;
    int j = 0;
    while (((i < n) && (j < m))) {
        if ((A[i] == B[j])) {
            i += 1;
            j += 1;
            if ((j == m)) {
                return 1;
            }
        } else {
            i = ((i - j) + 1);
            j = 0;
        }
    }
    return 0;
}
```
