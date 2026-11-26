#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop) */
/*@ Extern Coq (p070_strange_sort_list_spec : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p070_strange_sort_list */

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

IntArray *p070_strange_sort_list(int *lst, int lst_size)
/*@ With l
    Require 0 <= lst_size && lst_size < INT_MAX &&
            Zlength(l) == lst_size &&
            IntArray::full(lst, lst_size, l)
    Ensure exists out_l arr,
           p070_strange_sort_list_spec(l, out_l) &&
           __return != 0 &&
           arr != 0 &&
           __return -> data == arr &&
           __return -> size == lst_size &&
           IntArray::full(arr, lst_size, out_l) *
           IntArray::full(lst, lst_size, l)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = lst_size;
    out->data = malloc_int_array(lst_size);
    int *data = out->data;
    int *sorted = malloc_int_array(lst_size);
    int i;

    for (i = 0; i < lst_size; i++) {
        sorted[i] = lst[i];
    }

    sort_int_array(sorted, lst_size, lst_size, 1);

    for (i = 0; i < lst_size; i++) {
        if (i % 2 == 0) {
            data[i] = sorted[i / 2];
        } else {
            data[i] = sorted[lst_size - 1 - (i / 2)];
        }
    }

    free_int_array(sorted, lst_size);
    return out;
}
