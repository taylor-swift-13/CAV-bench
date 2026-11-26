#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

/*@ Extern Coq
      (mad_safe_input : list fp32 -> Z -> Prop)
      (mean_absolute_deviation_spec : list fp32 -> fp32 -> Prop)
 */
/*@ Import Coq Require Import p004_mean_absolute_deviation. */

float p004_mean_absolute_deviation(float *numbers, int numbers_size)
/*@ With (l : list fp32)
    Require
      0 < numbers_size &&
      numbers_size <= 16777216 &&
      Zlength(l) == numbers_size &&
      FloatArray::full(numbers, numbers_size, l) &&
      mad_safe_input(l, numbers_size)
    Ensure
      fp32_isFinite(__return) &&
      mean_absolute_deviation_spec(l, __return) &&
      FloatArray::full(numbers, numbers_size, l)
 */
{
  float sum = 0.0f;
  float avg;
  float msum = 0.0f;
  int i;

  for (i = 0; i < numbers_size; ++i) {
    sum += numbers[i];
  }

  avg = sum / numbers_size;

  for (i = 0; i < numbers_size; ++i) {
    float diff = numbers[i] - avg;
    if (diff < 0.0f) {
      diff = -diff;
    }
    msum += diff;
  }

  return msum / numbers_size;
}
