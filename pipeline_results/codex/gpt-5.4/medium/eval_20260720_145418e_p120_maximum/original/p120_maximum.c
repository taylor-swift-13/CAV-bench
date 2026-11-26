#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop) */
/*@ Extern Coq (p120_maximum_spec : list Z -> Z -> list Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p120_maximum */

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

void free_int_array(int *array, int size)
/*@ With l
    Require size >= 0 && Zlength(l) == size &&
            IntArray::full(array, size, l)
    Ensure emp
*/;

void sort_int_array(int *array, int init_size, int size, int ascending)
/*@ With l
    Require 0 <= size && size <= init_size && Zlength(l) == init_size &&
            IntArray::full(array, init_size, l)
    Ensure exists out_l,
           sort_int_array_spec(l, size, ascending, out_l) &&
           IntArray::full(array, init_size, out_l)
*/;

IntArray *p120_maximum(int *arr, int arr_size, int k)
/*@ With l
    Require 1 <= arr_size && arr_size <= 1000 &&
            0 <= k && k <= arr_size &&
            Zlength(l) == arr_size &&
            (forall (i : Z), (0 <= i && i < arr_size) => (-1000 <= l[i] && l[i] <= 1000)) &&
            IntArray::full(arr, arr_size, l)
    Ensure exists data out_l,
           __return != 0 &&
           p120_maximum_spec(l, k, out_l) &&
           Zlength(out_l) == k &&
           data_at(&(__return -> data), int *, data) *
           data_at(&(__return -> size), int, k) *
           IntArray::full(data, k, out_l) &&
           IntArray::full(arr, arr_size, l)
*/;

IntArray *p120_maximum(int *arr, int arr_size, int k)
{
    IntArray *out = malloc_int_array_struct();
    out->data = 0;
    out->size = 0;

    if (k <= 0) {
        out->data = malloc_int_array(0);
        out->size = 0;
        return out;
    }

    int *tmp = malloc_int_array(arr_size);
    int i;

    for (i = 0; i < arr_size; i++) {
        tmp[i] = arr[i];
    }

    sort_int_array(tmp, arr_size, arr_size, 1);

    out->data = malloc_int_array(k);
    int *data = out->data;

    for (i = 0; i < k; i++) {
        data[i] = tmp[arr_size - k + i];
    }

    out->size = k;
    free_int_array(tmp, arr_size);
    return out;
}
