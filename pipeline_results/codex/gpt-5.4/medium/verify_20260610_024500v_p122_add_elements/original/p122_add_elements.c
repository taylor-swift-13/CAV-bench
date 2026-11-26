/*
Given a non-empty vector of integers arr and an integer k, return
the sum of the elements with at most two digits from the first k elements of arr.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_122_pre: list Z -> Z -> Prop)
               (problem_122_spec: list Z -> Z -> Z -> Prop)
               (list_int_range: list Z -> Prop)
               (filtered_prefix_sum_bounded: list Z -> Z -> Prop) */
/*@ Import Coq Require Import p122_add_elements */

int p122_add_elements(int *arr, int arr_size, int k)
/*@ With lv
    Require
        1 <= arr_size && arr_size < INT_MAX &&
        1 <= k && k <= arr_size &&
        arr_size == Zlength(lv) &&
        problem_122_pre(lv, k) &&
        list_int_range(lv) &&
        filtered_prefix_sum_bounded(lv, k) &&
        IntArray::full(arr, arr_size, lv)
    Ensure
        problem_122_spec(lv, k, __return) &&
        IntArray::full(arr, arr_size, lv)
*/
{
    int s = 0;
    int i;

    for (i = 0; i < k; i++) {
        if (arr[i] >= -99 && arr[i] <= 99) {
            s += arr[i];
        }
    }
    return s;
}
