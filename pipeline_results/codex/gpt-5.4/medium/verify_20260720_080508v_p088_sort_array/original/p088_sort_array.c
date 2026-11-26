#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq (sorted_ascending : list Z -> Prop) */
/*@ Extern Coq (sorted_descending : list Z -> Prop) */
/*@ Extern Coq (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop) */
/*@ Extern Coq (sort_array_result : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p088_sort_array */

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return->data)) *
           undef_data_at(&(__return->size))
*/;

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

void sort_int_array(int *array, int init_size, int size, int ascending)
/*@ With l
    Require 0 <= size && size <= init_size && init_size < INT_MAX &&
            (ascending == 0 || ascending == 1) &&
            Zlength(l) == init_size &&
            IntArray::full(array, init_size, l)
    Ensure exists out_l,
           sort_int_array_spec(l, size, ascending, out_l) &&
           IntArray::full(array, init_size, out_l)
*/;

IntArray *p088_sort_array(int *array, int array_size)
/*@ With l
    Require 0 <= array_size && array_size < INT_MAX &&
            Zlength(l) == array_size &&
            (forall (i: Z), (0 <= i && i < array_size) => 0 <= Znth(i, l, 0)) &&
            (array_size == 0 || Znth(0, l, 0) + Znth(array_size - 1, l, 0) <= INT_MAX) &&
            IntArray::full(array, array_size, l)
    Ensure exists data, exists out_l,
           __return != 0 &&
           sort_array_result(l, out_l) &&
           data_at(&(__return->data), data) *
           data_at(&(__return->size), array_size) *
           IntArray::full(data, array_size, out_l) *
           IntArray::full(array, array_size, l)
*/
{
    IntArray *out = malloc_int_array_struct();
    int *data = malloc_int_array(array_size);
    int i;
    int ascending = 1;

    out->size = array_size;
    out->data = data;

    for (i = 0; i < array_size; ++i) {
        data[i] = array[i];
    }

    if (array_size > 0 && (array[0] + array[array_size - 1]) % 2 == 0) {
        ascending = 0;
    }

    sort_int_array(data, array_size, array_size, ascending);
    return out;
}
