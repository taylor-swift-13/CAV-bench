#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

/*@ Extern Coq
      (sum : list Z -> Z)
      (list_product : list Z -> Z)
      (partial_sums_in_int_range : list Z -> Prop)
      (partial_products_in_int_range : list Z -> Prop)
 */
/*@ Import Coq Require Import p008_sum_product */

int *malloc_int_array(int size)
/*@ Require size >= 0 && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
 */
;

int *p008_sum_product(int *numbers, int numbers_size)
/*@ With l
    Require
      0 <= numbers_size && numbers_size < INT_MAX &&
      Zlength(l) == numbers_size &&
      IntArray::full(numbers, numbers_size, l) &&
      (forall (i : Z),
        (0 <= i && i < numbers_size) =>
        (-2147483648 <= l[i] && l[i] <= 2147483647)) &&
      partial_sums_in_int_range(l) &&
      partial_products_in_int_range(l)
    Ensure
      IntArray::full(numbers, numbers_size, l) *
      IntArray::full(__return, 2, cons(sum(l), cons(list_product(l), nil)))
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
