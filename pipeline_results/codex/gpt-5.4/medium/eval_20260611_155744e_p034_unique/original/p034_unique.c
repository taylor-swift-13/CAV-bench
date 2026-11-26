/*
Return sorted unique elements in a vector.
>>> p034_unique({5, 3, 5, 2, 3, 3, 9, 0, 123})
{0, 2, 3, 5, 9, 123}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq
    (contains_spec : list Z -> Z -> Z -> Prop)
    (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop)
    (p034_unique_spec : list Z -> list Z -> Prop)
*/
/*@ Import Coq Require Import p034_unique */

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return -> data)) *
           undef_data_at(&(__return -> size))
*/;

int *malloc_int_array(int size)
/*@ Require size >= 0 && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

int contains(int *a, int n, int x)
/*@ With l0
    Require 0 <= n && n == Zlength(l0) && IntArray::full(a, n, l0)
    Ensure contains_spec(l0, x, __return) && IntArray::full(a, n, l0)
*/
{
    int i;

    for (i = 0; i < n; i++) {
        if (a[i] == x) {
            return 1;
        }
    }
    return 0;
}

void sort_int_array(int *array, int init_size, int size, int ascending)
/*@ With l0
    Require 0 <= size && size <= init_size && Zlength(l0) == init_size &&
            IntArray::full(array, init_size, l0)
    Ensure exists out_l,
           sort_int_array_spec(l0, size, ascending, out_l) &&
           IntArray::full(array, init_size, out_l)
*/;

IntArray *p034_unique(int *l, int l_size)
/*@ With lv
    Require 0 <= l_size && l_size < INT_MAX &&
            l_size == Zlength(lv) &&
            IntArray::full(l, l_size, lv)
    Ensure exists out_l data0,
           __return != 0 &&
           __return->data == data0 &&
           data0 != 0 &&
           0 <= __return->size && __return->size <= l_size &&
           __return->size == Zlength(out_l) &&
           p034_unique_spec(lv, out_l) &&
           IntArray::full(l, l_size, lv) *
           IntArray::full(data0, __return->size, out_l) *
           IntArray::undef_seg(data0, __return->size, l_size)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(l_size);
    int *data = out->data;
    int output_size = 0;
    int i;

    for (i = 0; i < l_size; i++) {
        int current = l[i];
        int in_output = contains(data, output_size, current);
        if (!in_output) {
            data[output_size] = current;
            output_size = output_size + 1;
        }
    }
    sort_int_array(data, l_size, output_size, 1);
    out->size = output_size;
    return out;
}
