#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (sum_product_sum : list Z -> Z) */
/*@ Extern Coq (sum_product_product : list Z -> Z) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p008_sum_product. */

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

int *p008_sum_product(int *numbers, int numbers_size)
/*@ With l
    Require 0 <= numbers_size && numbers_size < INT_MAX &&
            Zlength(l) == numbers_size &&
            IntArray::full(numbers, numbers_size, l) &&
            (forall (i: Z),
              (0 <= i && i <= numbers_size) =>
              INT_MIN <= sum_product_sum(sublist(0, i, l)) &&
              sum_product_sum(sublist(0, i, l)) <= INT_MAX &&
              INT_MIN <= sum_product_product(sublist(0, i, l)) &&
              sum_product_product(sublist(0, i, l)) <= INT_MAX)
    Ensure IntArray::full(numbers, numbers_size, l) *
           IntArray::full(__return, 2,
             cons(sum_product_sum(l), cons(sum_product_product(l), nil)))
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
