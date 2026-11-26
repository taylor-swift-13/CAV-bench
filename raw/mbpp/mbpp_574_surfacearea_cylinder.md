# MBPP 574 Surfacearea Cylinder

## Problem

Write a function to find the surface area of a cylinder.

## Signature

- Python: `surfacearea_cylinder(r: int, h: int) -> float`
- C entrypoint: `mbpp_574_surfacearea_cylinder`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert surfacearea_cylinder(10,5)==942.45`
- `assert surfacearea_cylinder(4,5)==226.18800000000002`
- `assert surfacearea_cylinder(4,10)==351.848`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 574.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def surfacearea_cylinder(r,h):
  surfacearea=((2*3.1415*r*r) +(2*3.1415*r*h))
  return surfacearea
```

## Reference Implementation

```c
double mbpp_574_surfacearea_cylinder(int r, int h) {
    double surfacearea = ((((2 * 3.1415) * r) * r) + (((2 * 3.1415) * r) * h));
    return surfacearea;
}
```
