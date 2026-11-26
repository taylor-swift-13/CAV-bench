#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
      (p163_generate_integers_result : Z -> Z -> list Z -> Prop)
*/
/*@ Import Coq Require Import p163_generate_integers */

typedef struct {
    int* data;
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

IntArray *p163_generate_integers(int a, int b)
/*@ With result prefix_suffix buf
    Require 1 <= a && a < INT_MAX &&
            1 <= b && b < INT_MAX &&
            emp
    Ensure __return != 0 &&
           buf != 0 &&
           p163_generate_integers_result(a, b, result) &&
           Zlength(result) <= 4 &&
           Zlength(prefix_suffix) == 10 - Zlength(result) &&
           store(&(__return -> data), buf) *
           store(&(__return -> size), Zlength(result)) *
           IntArray::full(buf, 10, app(result, prefix_suffix))
*/
{
    int m = 0;
    IntArray *out = malloc_int_array_struct();
    out->data = (void *)0;
    out->size = 0;
    if (b < a)
    {
        m = a;
        a = b;
        b = m;
    }

    int capacity = 10;
    out->data = malloc_int_array(capacity);
    int *data = out->data;
    if (data == 0) {
        return out;
    }
    int output_size = out->size;
    int i;

    for (i = a; i <= b; i++) {
        if (i < 10 && i % 2 == 0) {
            data[output_size] = i;
            output_size++;
        }
    }
    out->size = output_size;

    return out;
}
