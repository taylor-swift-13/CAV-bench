#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::missing_i: Z -> Z -> Z -> fp32 -> list fp32 -> Assertion)
               (FloatArray::seg: Z -> Z -> Z -> list fp32 -> Assertion)
               (FloatArray::seg_shape: Z -> Z -> Z -> Assertion)
               (FloatArray::full_shape: Z -> Z -> Assertion)
               (FloatArray::missing_i_shape : Z -> Z -> Z -> Z -> Assertion)
               (FloatArray::undef_full : Z -> Z -> Assertion)
               (FloatArray::undef_seg: Z -> Z -> Z -> Assertion)
               (FloatArray::undef_missing_i: Z -> Z -> Z -> Z -> Assertion)
*/

/*@ include strategies "float_array.strategies" */

/*@ Import Coq Require Import p004_mean_absolute_deviation */
/*@ Extern Coq (mean_absolute_deviation_spec : fp32 -> list fp32 -> Prop) */

float p004_mean_absolute_deviation(float *numbers, int numbers_size)
/*@ With (l : list fp32)
    Require 0 < numbers_size &&
            Zlength(l) == numbers_size &&
            FloatArray::full(numbers, numbers_size, l)
    Ensure mean_absolute_deviation_spec(__return, l) &&
           FloatArray::full(numbers, numbers_size, l)
*/
{
    float sum = 0.0f;
    float avg;
    float deviation_sum = 0.0f;
    float diff;
    int i;

    for (i = 0; i < numbers_size; ++i) {
        sum += numbers[i];
    }
    avg = sum / numbers_size;
    for (i = 0; i < numbers_size; ++i) {
        diff = numbers[i] - avg;
        if (diff < 0) {
            deviation_sum += -diff;
        } else {
            deviation_sum += diff;
        }
    }
    return deviation_sum / numbers_size;
}
