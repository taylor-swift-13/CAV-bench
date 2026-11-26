#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_3_spec: list Z -> bool -> Prop)
               (below_zero_prefix_safe: list Z -> Prop)
               (true: bool) (false: bool) */
/*@ Import Coq Require Import p003_below_zero */

int p003_below_zero(int *operations, int operations_size)
/*@ With input_l
    Require
        0 <= operations_size && operations_size < INT_MAX &&
        operations_size == Zlength(input_l) &&
        below_zero_prefix_safe(input_l) &&
        IntArray::full(operations, operations_size, input_l)
    Ensure
        (((__return == 1) && problem_3_spec(input_l, true)) ||
         ((__return == 0) && problem_3_spec(input_l, false))) &&
        IntArray::full(operations, operations_size, input_l)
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
