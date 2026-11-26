#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_110_spec: list Z -> list Z -> Z -> Prop)
               (count_even_list: list Z -> Z) */
/*@ Import Coq Require Import p110_exchange */

int p110_exchange(int* lst1, int lst1_size, int* lst2, int lst2_size)
/*@ With l1 l2
    Require
        0 < lst1_size &&
        0 < lst2_size &&
        lst1_size + lst2_size <= INT_MAX &&
        Zlength(l1) == lst1_size &&
        Zlength(l2) == lst2_size &&
        IntArray::full(lst1, lst1_size, l1) *
        IntArray::full(lst2, lst2_size, l2)
    Ensure
        problem_110_spec(l1, l2, __return) &&
        IntArray::full(lst1, lst1_size, l1) *
        IntArray::full(lst2, lst2_size, l2)
*/
{
    int num = 0;

    for (int i = 0; i < lst1_size; i++) {
        if (lst1[i] % 2 == 0) {
            num += 1;
        }
    }

    for (int i = 0; i < lst2_size; i++) {
        if (lst2[i] % 2 == 0) {
            num += 1;
        }
    }

    if (num >= lst1_size) {
        return 1;
    }
    return 0;
}
