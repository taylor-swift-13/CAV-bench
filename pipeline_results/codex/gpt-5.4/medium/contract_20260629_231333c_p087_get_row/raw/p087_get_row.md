# P087 Get row

## Problem (HumanEval 87)

You are given a 2 dimensional data, as a nested vectors,
which is similar to matrix, however, unlike matrices,
each row may contain a different number of columns.
Given lst, && integer x, find integers x in the vector,
&& return vector of vectors, {{x1, y1}, {x2, y2} ...} such that
each vector is a coordinate - {row, columns}, starting with 0.
Sort coordinates initially by rows in ascending order.
Also, sort coordinates of the row by columns in descending order.

Examples:
p087_get_row({
  {1,2,3,4,5,6},
  {1,2,3,4,1,6},
  {1,2,3,4,5,1}
}, 1) == {{0, 0}, {1, 4}, {1, 0}, {2, 5}, {2, 0}}
p087_get_row({}, 1) == {}
p087_get_row({{}, {1}, {1, 2, 3}}, 3) == {{2, 2}}

## Stub Function Specifications

Contract stage must preserve every helper/external function called by the reference implementation as an explicit stub with a function contract. Implement logical meaning with definition-only Coq in the companion `.v`. Do not use `Axiom`, `Parameter`, `Hypothesis`, `Admitted`, or proof-only assumptions for stub semantics.

### `malloc` for `int` arrays

Raw allocation pattern: `(int*)malloc((size_t)size * sizeof(int))`. In QCP input, replace it with a typed integer-array allocator stub.

Contract shape:

```c
int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;
```

### `realloc` for `int` arrays

Raw allocation pattern: `(int*)realloc(old, (size_t)new_size * sizeof(int))`. In QCP input, either replace it with this typed grow-array stub or rewrite the program to allocate a provable upper bound up front.

Contract shape:

```c
int *realloc_int_array(int *old, int old_size, int new_size)
/*@ With old_l
    Require 0 <= old_size && old_size <= new_size && new_size < INT_MAX &&
            Zlength(old_l) == old_size &&
            IntArray::full(old, old_size, old_l)
    Ensure __return != 0 &&
           IntArray::full(__return, old_size, old_l) *
           IntArray::undef_seg(__return, old_size, new_size)
*/;
```

## Reference Implementation

```c
typedef struct {
  int* data;
  int size;
} IntArray;

IntArray p087_get_row(int** lst, const int* row_sizes, int rows, int x){
  IntArray out;
  int cap = 16;
  out.size = 0;
  out.data = (int*)malloc((size_t)cap * 2 * sizeof(int));
  if (out.data == NULL) return out;
  for (int i=0;i<rows;i++)
  for (int j=row_sizes[i]-1;j>=0;j-=1)
  if (lst[i][j]==x) {
    if (out.size == cap) {
      int new_cap = cap * 2;
      int* tmp = (int*)realloc(out.data, (size_t)new_cap * 2 * sizeof(int));
      if (tmp == NULL) return out;
      out.data = tmp;
      cap = new_cap;
    }
    out.data[out.size * 2] = i;
    out.data[out.size * 2 + 1] = j;
    out.size += 1;
  }
    return out;
}
```
