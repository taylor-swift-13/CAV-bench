#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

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

IntArray *p068_pluck(int *arr, int arr_size)
/*@ With l
    Require 0 <= arr_size && arr_size <= 10000 &&
            Zlength(l) == arr_size &&
            (forall (i: Z), (0 <= i && i < arr_size) => 0 <= l[i]) &&
            IntArray::full(arr, arr_size, l)
    Ensure exists out_data out_contents,
             __return != 0 &&
             out_data != 0 &&
             __return -> data == out_data &&
             Zlength(out_contents) == 2 &&
             ((__return -> size == 0) || (__return -> size == 2)) &&
             ((__return -> size == 0) =>
               (forall (k: Z), (0 <= k && k < arr_size) => l[k] % 2 != 0)) &&
             ((__return -> size == 2) =>
               (exists idx value,
                 out_contents == cons(value, cons(idx, nil)) &&
                 0 <= idx && idx < arr_size &&
                 value == l[idx] &&
                 value % 2 == 0 &&
                 (forall (k: Z), (0 <= k && k < arr_size && l[k] % 2 == 0) => value <= l[k]) &&
                 (forall (k: Z), (0 <= k && k < idx) => l[k] != value))) &&
             ((exists k, 0 <= k && k < arr_size && l[k] % 2 == 0) => __return -> size == 2) &&
             IntArray::full(arr, arr_size, l) *
             IntArray::full(out_data, 2, out_contents)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->data = malloc_int_array(2);
    out->size = 0;
    int *data = out->data;
    int i;

    for (i = 0; i < arr_size; i++) {
        if (arr[i] % 2 == 0 && (out->size == 0 || arr[i] < data[0])) {
            data[0] = arr[i];
            data[1] = i;
            out->size = 2;
        }
    }

    return out;
}
