/*
Given a non-empty vector of integers, return the sum of all of the odd elements
that are in even positions (0-indexed).
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_121_spec: list Z -> Z -> Prop)
               (list_int_range: list Z -> Prop)
               (even_position_odd_sum_int_range: list Z -> Z -> Prop) */
/*@ Import Coq Require Import p121_solutions */

int p121_solutions(int *lst, int lst_size)
/*@ With lv (lst0: Z) (lst_size0: Z)
    Require
        lst == lst0 &&
        lst_size == lst_size0 &&
        0 < lst_size0 &&
        lst_size0 <= INT_MAX / 2 &&
        list_int_range(lv) &&
        even_position_odd_sum_int_range(lv, (lst_size0 + 1) / 2) &&
        IntArray::full(lst, lst_size, lv)
    Ensure
        problem_121_spec(lv, __return) &&
        IntArray::full(lst0, lst_size0, lv)
*/
{
    int s = 0;
    int i;

    for (i = 0; i * 2 < lst_size; i++)
        if (lst[i * 2] % 2 == 1) s += lst[i * 2];
    return s;
}
