# MBPP 583 Catalan Number

## Problem

Write a function for nth catalan number.

## Signature

- Python: `catalan_number(num: int) -> int`
- C entrypoint: `mbpp_583_catalan_number`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert catalan_number(10)==16796`
- `assert catalan_number(9)==4862`
- `assert catalan_number(7)==429`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 583.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def catalan_number(num):
    if num <=1:
         return 1   
    res_num = 0
    for i in range(num):
        res_num += catalan_number(i) * catalan_number(num-i-1)
    return res_num
```

## Reference Implementation

```c
int mbpp_583_catalan_number(int num) {
    if ((num <= 1)) {
        return 1;
    }
    int res_num = 0;
    int i;
    for (i = 0; i < num; i++) {
        res_num += (mbpp_583_catalan_number(i) * mbpp_583_catalan_number(((num - i) - 1)));
    }
    return res_num;
}
```
