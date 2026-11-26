/*
Create a function that returns a vector (a, b), where "a" is
the largest of negative integers, && "b" is the smallest
of positive integers in a vector.
If there is no negative || positive integers, return them as 0.

Examples:
p136_largest_smallest_integers({2, 4, 1, 3, 5, 7}) == {0, 1}
p136_largest_smallest_integers({}) == {0, 0}
p136_largest_smallest_integers({0}) == {0, 0}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p136_largest_smallest_integers */
/*@ Extern Coq (LargestNegativeOrZero : list Z -> Z -> Prop) */
/*@ Extern Coq (SmallestPositiveOrZero : list Z -> Z -> Prop) */

typedef struct {
    int *data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return -> data), int*) *
           undef_data_at(&(__return -> size), int)
*/;

int *malloc_int_array(int size)
/*@ Require size >= 0 && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

IntArray *p136_largest_smallest_integers(int *lst, int lst_size)
/*@ With (lv : list Z)
    Require 0 <= lst_size && lst_size < INT_MAX &&
            Zlength(lv) == lst_size &&
            IntArray::full(lst, lst_size, lv)
    Ensure exists out_data a b,
            LargestNegativeOrZero(lv, a) &&
            SmallestPositiveOrZero(lv, b) &&
            IntArray::full(lst, lst_size, lv) *
            store(&(__return -> data), int*, out_data) *
            store(&(__return -> size), int, 2) *
            IntArray::full(out_data, 2, cons(a, cons(b, nil)))
*/
{
    int maxneg = 0, minpos = 0;
    int i;

    for (i = 0; i < lst_size; i++) {
        if (lst[i] < 0 && (maxneg == 0 || lst[i] > maxneg)) {
            maxneg = lst[i];
        }
        if (lst[i] > 0 && (minpos == 0 || lst[i] < minpos)) {
            minpos = lst[i];
        }
    }

    IntArray *out = malloc_int_array_struct();
    out->data = malloc_int_array(2);
    out->size = 2;
    int *data = out->data;
    data[0] = maxneg;
    data[1] = minpos;
    return out;
}
