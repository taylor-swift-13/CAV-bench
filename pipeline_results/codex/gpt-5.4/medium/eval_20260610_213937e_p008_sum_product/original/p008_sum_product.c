/*
For a given vector of integers, return a vector consisting of a sum && a product of all the integers in a vector.
Empty sum should be equal to 0 && empty product should be equal to 1.
>>> p008_sum_product({})
(0, 1)
>>> p008_sum_product({1, 2, 3, 4})
(10, 24)
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (sum_list: list Z -> Z)
               (product_list: list Z -> Z)
               (list_int_range: list Z -> Prop)
               (prefix_sum_product_int_range: list Z -> Prop) */
/*@ Import Coq Require Import p008_sum_product */

int *malloc_int_array(int size)
/*@ Require size >= 0 && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

int *p008_sum_product(int *numbers, int numbers_size)
/*@ With l
    Require
        0 <= numbers_size && numbers_size < INT_MAX &&
        list_int_range(l) &&
        prefix_sum_product_int_range(l) &&
        IntArray::full(numbers, numbers_size, l)
    Ensure
        __return != 0 &&
        IntArray::full(numbers, numbers_size, l) *
        IntArray::full(__return, 2, cons(sum_list(l), cons(product_list(l), nil)))
*/
{
    int sum = 0;
    int product = 1;
    int i;
    int *out = malloc_int_array(2);

    for (i = 0; i < numbers_size; i++) {
        sum += numbers[i];
        product *= numbers[i];
    }

    out[0] = sum;
    out[1] = product;
    return out;
}
