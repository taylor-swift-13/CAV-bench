/*
Write a function that takes an array of numbers as input and returns
the number of elements in the array that are greater than 10 and both
first and last digits of a number are odd (1, 3, 5, 7, 9).
For example:
p146_specialFilter([15, -73, 14, -15]) => 1
p146_specialFilter([33, -2, -3, 45, 21, 109]) => 2
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_146_spec: list Z -> Z -> Prop)
               (special_filter_int_range: list Z -> Prop) */
/*@ Import Coq Require Import p146_specialFilter */

int p146_specialFilter(int *nums, int nums_size)
/*@ With lv (nums0: Z) (nums_size0: Z)
    Require
        nums == nums0 &&
        nums_size == nums_size0 &&
        0 <= nums_size0 &&
        nums_size0 < INT_MAX &&
        nums_size0 == Zlength(lv) &&
        special_filter_int_range(lv) &&
        IntArray::full(nums, nums_size, lv)
    Ensure
        problem_146_spec(lv, __return) &&
        IntArray::full(nums0, nums_size0, lv)
*/
{
    int num = 0;
    int i;

    for (i = 0; i < nums_size; i++) {
        if (nums[i] > 10) {
            int first;
            int last;
            first = nums[i];
            last = nums[i] % 10;

            while (first >= 10) {
                first /= 10;
            }
            if (first % 2 == 1 && last % 2 == 1) {
                num += 1;
            }
        }
    }
    return num;
}
