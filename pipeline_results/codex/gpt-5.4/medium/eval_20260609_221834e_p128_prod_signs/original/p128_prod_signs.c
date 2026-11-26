#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (he_abs_spec: Z -> Z -> Prop)
               (problem_128_pre: list Z -> Prop)
               (problem_128_spec: list Z -> Z -> Prop) */
/*@ Import Coq Require Import p128_prod_signs */

int abs(int x)
/*@ Require INT_MIN < x && x <= INT_MAX
    Ensure he_abs_spec(x, __return)
*/;

int p128_prod_signs(int *arr, int arr_size)
/*@ With lv
    Require
        0 <= arr_size && arr_size < INT_MAX &&
        problem_128_pre(lv) &&
        IntArray::full(arr, arr_size, lv)
    Ensure
        problem_128_spec(lv, __return) &&
        IntArray::full(arr, arr_size, lv)
*/
{
    if (arr_size == 0) {
        return -32768;
    }

    int i;
    int sum = 0;
    int prods = 1;

    for (i = 0; i < arr_size; i++) {
        int current = arr[i];
        int mag = abs(current);

        sum += mag;
        if (current == 0) {
            prods = 0;
        }
        if (current < 0) {
            prods = -prods;
        }
    }

    return sum * prods;
}
