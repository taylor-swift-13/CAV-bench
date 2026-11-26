#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (sum : list Z -> Z) */

int p003_below_zero(int *operations, int operations_size)
/*@ With (l : list Z)
    Require
      0 <= operations_size &&
      Zlength(l) == operations_size &&
      IntArray::full(operations, operations_size, l) &&
      (forall (k: Z),
        (0 <= k && k <= operations_size) =>
        (INT_MIN <= sum(sublist(0, k, l)) &&
         sum(sublist(0, k, l)) <= INT_MAX))
    Ensure
      IntArray::full(operations, operations_size, l) &&
      ((__return == 1 &&
        exists (k: Z),
          1 <= k && k <= operations_size &&
          sum(sublist(0, k, l)) < 0) ||
       (__return == 0 &&
        forall (k: Z),
          (1 <= k && k <= operations_size) =>
          0 <= sum(sublist(0, k, l))))
*/
{
    int num = 0;
    int i;

    for (i = 0; i < operations_size; i++) {
        num += operations[i];
        if (num < 0) {
            return 1;
        }
    }
    return 0;
}
