/*
This function will take a vector of integers. For all entries in the vector, the function shall square the integer entry if its index is a
multiple of 3 && will cube the integer entry if its index is a multiple of 4 && ! a multiple of 3. The function will !
change the entries in the vector whose indexes are ! a multiple of 3 || 4. The function shall then return the sum of all entries.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_142_spec: list Z -> Z -> Prop)
               (list_int_range: list Z -> Prop)
               (transformed_entries_safe: list Z -> Prop)
               (transformed_prefix_sum_bounded: list Z -> Z -> Prop) */
/*@ Import Coq Require Import p142_sum_squares */

int p142_sum_squares(int *lst, int lst_size)
/*@ With lv (lst0: Z) (lst_size0: Z)
    Require
        lst == lst0 &&
        lst_size == lst_size0 &&
        0 <= lst_size0 && lst_size0 < INT_MAX &&
        lst_size0 == Zlength(lv) &&
        list_int_range(lv) &&
        transformed_entries_safe(lv) &&
        transformed_prefix_sum_bounded(lv, lst_size0) &&
        IntArray::full(lst, lst_size, lv)
    Ensure
        problem_142_spec(lv, __return) &&
        IntArray::full(lst0, lst_size0, lv)
*/
{
    int sum = 0;
    int i;

    for (i = 0; i < lst_size; i++)
        if (i % 3 == 0) sum += lst[i] * lst[i];
        else if (i % 4 == 0) sum += lst[i] * lst[i] * lst[i];
        else sum += lst[i];
    return sum;
}
