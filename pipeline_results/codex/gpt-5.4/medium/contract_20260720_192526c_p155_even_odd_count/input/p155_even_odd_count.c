/*
Given an integer. return a vector that has the number of even && odd digits respectively.
Example:
    p155_even_odd_count(-12) ==> {1, 1}
    p155_even_odd_count(123) ==> {1, 2}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (he_abs_spec : Z -> Z -> Prop) */
/*@ Extern Coq (digits_count_by_parity : Z -> list Z) */
/*@ Import Coq Require Import p155_even_odd_count */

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

int abs(int x)
/*@ Require INT_MIN < x && x <= INT_MAX
    Ensure he_abs_spec(x, __return)
*/;

IntArray *p155_even_odd_count(int num)
/*@ With outv
    Require INT_MIN < num && num <= INT_MAX
    Ensure exists data,
             __return != 0 &&
             outv == digits_count_by_parity(num) &&
             data_at(&(__return -> data), data) *
             data_at(&(__return -> size), 2) *
             IntArray::full(data, 2, outv)
*/
{
    int w = abs(num);
    int n1 = 0, n2 = 0;
    int d = 0;
    if (w == 0) n2 = 1;

    while (w > 0) {
        d = w % 10;
        if (d % 2 == 1) {
            n1 += 1;
        } else {
            n2 += 1;
        }
        w /= 10;
    }
    IntArray *out = malloc_int_array_struct();
    out->data = malloc_int_array(2);
    out->size = 2;
    int *data = out->data;
    data[0] = n2;
    data[1] = n1;
    return out;
}
