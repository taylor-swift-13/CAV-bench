#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq (Permutation : list Z -> list Z -> Prop) */
/*@ Extern Coq (increasing : list Z -> Prop) */
/*@ Extern Coq (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop) */
/*@ Extern Coq (p033_sort_third_spec : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p033_sort_third */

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

IntArray *p033_sort_third(int *l, int l_size)
/*@ With xs
    Require 0 <= l_size && l_size < INT_MAX &&
            Zlength(xs) == l_size &&
            IntArray::full(l, l_size, xs)
    Ensure exists out_data, exists out_xs,
           __return != 0 &&
           __return -> data == out_data &&
           __return -> size == l_size &&
           p033_sort_third_spec(xs, out_xs) &&
           IntArray::full(l, l_size, xs) *
           IntArray::full(out_data, l_size, out_xs)
*/
{
    IntArray *out = malloc_int_array_struct();
    int third_size = (l_size + 2) / 3;
    int i;
    int j;

    out->size = l_size;
    out->data = malloc_int_array(l_size);

    int *data = out->data;
    int *third = malloc_int_array(third_size);

    for (i = 0; i * 3 < l_size; i++) {
        third[i] = l[i * 3];
    }

    sort_int_array(third, third_size, third_size, 1);

    j = 0;
    for (i = 0; i < l_size; i++) {
        if (i % 3 == 0) {
            data[i] = third[j];
            j = j + 1;
        } else {
            data[i] = l[i];
        }
    }

    free_int_array(third, third_size);
    return out;
}
