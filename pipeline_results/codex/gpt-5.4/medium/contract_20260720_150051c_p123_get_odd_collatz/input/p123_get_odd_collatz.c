#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq
    (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop)
    (p123_get_odd_collatz_pre : Z -> Prop)
    (p123_get_odd_collatz_spec : Z -> list Z -> Prop)
*/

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

void sort_int_array(int *array, int init_size, int size, int ascending)
/*@ With l
    Require 0 <= size && size <= init_size && Zlength(l) == init_size &&
            IntArray::full(array, init_size, l)
    Ensure exists out_l,
           sort_int_array_spec(l, size, ascending, out_l) &&
           IntArray::full(array, init_size, out_l)
*/;

IntArray *p123_get_odd_collatz(int n)
/*@ Require p123_get_odd_collatz_pre(n)
    Ensure __return != 0 &&
           exists data_l data_ptr,
             p123_get_odd_collatz_spec(n, data_l) &&
             __return->size == Zlength(data_l) &&
             data_at(&(__return -> data), int *, data_ptr) *
             data_at(&(__return -> size), int, Zlength(data_l)) *
             IntArray::full(data_ptr, Zlength(data_l), data_l) *
             IntArray::undef_seg(data_ptr, Zlength(data_l), 1024)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(1024);
    int *data = out->data;
    int output_size = 0;

    data[output_size] = 1;
    output_size = output_size + 1;

    while (n != 1) {
        if (n % 2 == 1) {
            data[output_size] = n;
            output_size++;
            n = n * 3 + 1;
        } else {
            n = n / 2;
        }
    }

    sort_int_array(data, 1024, output_size, 1);

    out->size = output_size;
    return out;
}
