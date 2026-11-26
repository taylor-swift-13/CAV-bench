# MBPP 521 Check Isosceles

## Problem

Write a function to print check if the triangle is scalene or not.

## Signature

- Python: `check_isosceles(x: int, y: int, z: int) -> bool`
- C entrypoint: `mbpp_521_check_isosceles`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert check_isosceles(6,8,12)==True`
- `assert check_isosceles(6,6,12)==False`
- `assert check_isosceles(6,15,20)==True`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 521.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def check_isosceles(x,y,z):
  if x!=y & y!=z & z!=x:
	   return True
  else:
     return False
```

## Reference Implementation

```c
int mbpp_521_check_isosceles(int x, int y, int z) {
    if (((x != (y & y)) && ((y & y) != (z & z)) && ((z & z) != x))) {
        return 1;
    } else {
        return 0;
    }
}
```
