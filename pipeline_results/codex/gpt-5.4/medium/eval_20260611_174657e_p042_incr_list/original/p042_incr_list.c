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
*/
;

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/
;

IntArray *p042_incr_list(int *l, int l_size)
/*@ With l0
    Require 0 <= l_size && l_size < INT_MAX &&
            Zlength(l0) == l_size &&
            IntArray::full(l, l_size, l0) &&
            (forall (i: Z), (0 <= i && i < l_size) => l0[i] < INT_MAX)
    Ensure exists out_data out_l,
             __return != 0 &&
             out_data != 0 &&
             Zlength(out_l) == l_size &&
             (forall (i: Z), (0 <= i && i < l_size) => out_l[i] == l0[i] + 1) &&
             IntArray::full(l, l_size, l0) *
             store(&(__return -> data), out_data) *
             store(&(__return -> size), l_size) *
             IntArray::full(out_data, l_size, out_l)
*/
{
    int i;
    IntArray *out = malloc_int_array_struct();
    out->size = l_size;
    out->data = malloc_int_array(l_size);
    int *data = out->data;

    for (i = 0; i < l_size; ++i) {
        data[i] = l[i] + 1;
    }
    return out;
}
