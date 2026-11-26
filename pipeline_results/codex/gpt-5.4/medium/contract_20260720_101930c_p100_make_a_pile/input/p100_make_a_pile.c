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

IntArray *p100_make_a_pile(int n)
/*@ With l
    Require 0 < n && 3 * n - 2 <= INT_MAX
    Ensure __return != 0 &&
           exists data,
             store(&(__return -> data), data) *
             store(&(__return -> size), n) *
             IntArray::full(data, n, l) &&
             Zlength(l) == n &&
             (forall (i: Z), (0 <= i && i < n) => l[i] == n + 2 * i)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = n;
    out->data = malloc_int_array(n);
    int *data = out->data;
    int i;

    for (i = 0; i < n; i++) {
        data[i] = n + 2 * i;
    }
    return out;
}
