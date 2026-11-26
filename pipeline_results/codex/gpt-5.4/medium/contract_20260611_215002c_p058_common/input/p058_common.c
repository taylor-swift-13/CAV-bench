/*
Return sorted unique common elements for two vectors.
>>> p058_common({1, 4, 3, 34, 653, 2, 5}, {5, 7, 1, 5, 9, 653, 121})
{1, 5, 653}
>>> p058_common({5, 3, 2, 8}, {3, 2})
{2, 3}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq (contains_spec : list Z -> Z -> Z -> Prop) */
/*@ Extern Coq (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop) */
/*@ Extern Coq (common_elements_spec : list Z -> list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p058_common */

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
/*@ With l
    Require 0 <= n && n == Zlength(l) && IntArray::full(a, n, l)
    Ensure contains_spec(l, x, __return) && IntArray::full(a, n, l)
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
/*@ With l
    Require 0 <= size && size <= init_size && Zlength(l) == init_size &&
            IntArray::full(array, init_size, l)
    Ensure exists out_l,
           sort_int_array_spec(l, size, ascending, out_l) &&
           IntArray::full(array, init_size, out_l)
*/;

IntArray *p058_common(int *l1, int l1_size, int *l2, int l2_size)
/*@ With l1v l2v
    Require 0 <= l1_size && l1_size < INT_MAX &&
            0 <= l2_size && l2_size < INT_MAX &&
            Zlength(l1v) == l1_size &&
            Zlength(l2v) == l2_size &&
            IntArray::full(l1, l1_size, l1v) *
            IntArray::full(l2, l2_size, l2v)
    Ensure exists out_data out_size out_l,
           __return != 0 &&
           0 <= out_size && out_size <= l1_size &&
           Zlength(out_l) == l1_size &&
           __return -> data == out_data &&
           __return -> size == out_size &&
           common_elements_spec(l1v, l2v, sublist(0, out_size, out_l)) &&
           IntArray::full(out_data, l1_size, out_l) *
           IntArray::full(l1, l1_size, l1v) *
           IntArray::full(l2, l2_size, l2v)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(l1_size);
    int *data = out->data;
    int output_size = 0;
    int i;

    /* Verification-friendly rewrite: fully initialize the backing buffer. */
    for (i = 0; i < l1_size; i++) {
        data[i] = 0;
    }

    for (i = 0; i < l1_size; i++) {
        int current = l1[i];
        int in_output = contains(data, output_size, current);
        if (!in_output) {
            int in_l2 = contains(l2, l2_size, current);
            if (in_l2) {
                data[output_size] = current;
                output_size = output_size + 1;
            }
        }
    }

    sort_int_array(data, l1_size, output_size, 1);
    out->size = output_size;
    return out;
}
