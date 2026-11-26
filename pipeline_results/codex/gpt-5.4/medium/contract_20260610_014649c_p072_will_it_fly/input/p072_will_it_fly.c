#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_72_spec: list Z -> Z -> bool -> Prop)
               (will_it_fly_prefix_safe: list Z -> Prop)
               (true: bool) (false: bool) */
/*@ Import Coq Require Import p072_will_it_fly */

int p072_will_it_fly(int *q, int q_size, int w)
/*@ With input_l
    Require
        0 <= q_size && q_size < INT_MAX &&
        q_size == Zlength(input_l) &&
        will_it_fly_prefix_safe(input_l) &&
        IntArray::full(q, q_size, input_l)
    Ensure
        (((__return == 1) && problem_72_spec(input_l, w, true)) ||
         ((__return == 0) && problem_72_spec(input_l, w, false))) &&
        IntArray::full(q, q_size, input_l)
*/
{
    int s = 0;
    int i;

    for (i = 0; i < q_size; i++) {
        if (q[i] != q[q_size - 1 - i]) return 0;
        s += q[i];
    }
    if (s > w) return 0;
    return 1;
}
