# MBPP 535 Topbottom Surfacearea

## Problem

Write a function to find the top or bottom surface area of a cylinder.

## Signature

- Python: `topbottom_surfacearea(r: int) -> float`
- C entrypoint: `mbpp_535_topbottom_surfacearea`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert topbottom_surfacearea(10)==314.15000000000003`
- `assert topbottom_surfacearea(5)==78.53750000000001`
- `assert topbottom_surfacearea(4)==50.264`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 535.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def topbottom_surfacearea(r):
  toporbottomarea=3.1415*r*r
  return toporbottomarea
```

## Reference Implementation

```c
double mbpp_535_topbottom_surfacearea(int r) {
    double toporbottomarea = ((3.1415 * r) * r);
    return toporbottomarea;
}
```
