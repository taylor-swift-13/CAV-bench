#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p003_below_zero(int *operations, int operations_size)
/*@ With l
    Require 0 <= operations_size && operations_size < INT_MAX &&
            Zlength(l) == operations_size &&
            IntArray::full(operations, operations_size, l) &&
            (forall (i: Z), (0 <= i && i <= operations_size) =>
                INT_MIN <= sum(sublist(0, i, l)) && sum(sublist(0, i, l)) <= INT_MAX)
    Ensure IntArray::full(operations, operations_size, l) &&
           ((__return == 1 &&
             exists i, 0 < i && i <= operations_size && sum(sublist(0, i, l)) < 0) ||
            (__return == 0 &&
             (forall (i: Z), (0 < i && i <= operations_size) => 0 <= sum(sublist(0, i, l)))))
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
