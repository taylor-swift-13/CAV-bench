#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_126_spec: list Z -> bool -> Prop)
               (problem_126_pre: list Z -> Prop)
               (true: bool) (false: bool) */
/*@ Import Coq Require Import p126_is_sorted */

int p126_is_sorted(int *lst, int lst_size)
/*@ With input_l
    Require
        0 <= lst_size && lst_size <= INT_MAX &&
        lst_size == Zlength(input_l) &&
        problem_126_pre(input_l) &&
        IntArray::full(lst, lst_size, input_l)
    Ensure
        (((__return == 1) && problem_126_spec(input_l, true)) ||
         ((__return == 0) && problem_126_spec(input_l, false))) &&
        IntArray::full(lst, lst_size, input_l)
*/
{
    for (int i = 1; i < lst_size; i++)
    {
        if (lst[i] < lst[i - 1]) return 0;
        if (i >= 2 && lst[i] == lst[i - 1] && lst[i] == lst[i - 2]) return 0;
    }
    return 1;
}
