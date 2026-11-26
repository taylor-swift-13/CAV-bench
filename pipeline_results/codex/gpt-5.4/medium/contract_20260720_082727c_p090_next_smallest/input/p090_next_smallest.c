#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (sort_int_array_spec : list Z -> Z -> Z -> list Z -> Prop) */
/*@ Extern Coq (p090_next_smallest_spec : list Z -> Z -> Prop) */

/*@ Import Coq Require Import SimpleC.EE.humaneval.p090_next_smallest */

void sort_int_array(int *array, int init_size, int size, int ascending)
/*@ With l
    Require 0 <= size && size <= init_size && init_size <= INT_MAX &&
            (ascending == 0 || ascending == 1) &&
            Zlength(l) == init_size &&
            IntArray::full(array, init_size, l)
    Ensure exists out_l,
           sort_int_array_spec(l, size, ascending, out_l) &&
           IntArray::full(array, init_size, out_l)
*/;

int p090_next_smallest(int *lst, int lst_size)
/*@ With l
    Require 0 <= lst_size && lst_size <= INT_MAX &&
            Zlength(l) == lst_size &&
            IntArray::full(lst, lst_size, l)
    Ensure exists out_l,
           sort_int_array_spec(l, lst_size, 1, out_l) &&
           p090_next_smallest_spec(l, __return) &&
           IntArray::full(lst, lst_size, out_l)
*/
{
    int i;

    if (lst_size <= 1) {
        return -1;
    }

    sort_int_array(lst, lst_size, lst_size, 1);

    for (i = 1; i < lst_size; i++) {
        if (lst[i] != lst[i - 1]) {
            return lst[i];
        }
    }
    return -1;
}
