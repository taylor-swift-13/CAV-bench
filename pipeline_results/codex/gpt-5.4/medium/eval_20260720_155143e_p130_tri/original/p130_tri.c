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
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

IntArray *p130_tri(int n)
/*@ With (l : list Z)
    Require 0 <= n && n <= 92677
    Ensure __return != 0 &&
           exists data,
             __return->data == data &&
             Zlength(l) == n + 1 &&
             l[0] == 1 &&
             (n == 0 || l[1] == 3) &&
             (forall (i: Z),
                 (2 <= i && i <= n) =>
                 ((((i % 2) == 0) && l[i] == 1 + i / 2) ||
                  (((i % 2) != 0) && l[i] == l[i - 1] + l[i - 2] + 1 + (i + 1) / 2))) &&
             data_at(&(__return -> data), int *, data) *
             data_at(&(__return -> size), int, n + 1) *
             IntArray::full(data, n + 1, l)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = n + 1;
    out->data = malloc_int_array(n + 1);
    int *data = out->data;
    data[0] = 1;
    if (n == 0) return out;
    data[1] = 3;
    int i;

    for (i = 2; i <= n; i++) {
        if (i % 2 == 0) {
            data[i] = 1 + i / 2;
        } else {
            data[i] = data[i - 1] + data[i - 2] + 1 + (i + 1) / 2;
        }
    }
    return out;
}
