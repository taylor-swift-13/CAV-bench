/*
Check if in given vector of numbers, are any two numbers closer to each other than
given threshold.
>>> p000_has_close_elements({1.0, 2.0, 3.0}, 0.5)
false
>>> p000_has_close_elements({1.0, 2.8, 3.0, 4.0, 5.0, 2.0}, 0.3)
true
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (FloatArray::full : Z -> Z -> list Z -> Assertion)
               (FloatArray::missing_i: Z -> Z -> Z -> Z -> list Z -> Assertion)
               (FloatArray::seg: Z -> Z -> Z -> list Z -> Assertion)
               (FloatArray::undef_full: Z -> Z -> Assertion)
               (FloatArray::undef_seg: Z -> Z -> Z -> Assertion)
               (FloatArray::undef_missing_i: Z -> Z -> Z -> Z -> Assertion)
               (problem_0_spec: {A} -> list Z -> A -> bool -> Prop)
               (true: bool) (false: bool) */

/*@ include strategies "int_array.strategies" */

int p000_has_close_elements(float *numbers, int numbers_size, float threshold)
/*@ With lv
    Require
        0 <= numbers_size && numbers_size < INT_MAX &&
        FloatArray::full(numbers, numbers_size, lv)
    Ensure
        ((__return != 0) && problem_0_spec(lv, threshold, true) ||
         (__return == 0) && problem_0_spec(lv, threshold, false)) &&
        FloatArray::full(numbers, numbers_size, lv)
*/
{
    int i;
    int j;

    for (i = 0; i < numbers_size; i++) {
        for (j = i + 1; j < numbers_size; j++) {
            float diff = numbers[i] - numbers[j];

            if (diff < threshold && -threshold < diff) {
                return 1;
            }
        }
    }

    return 0;
}
