#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

/*@ Extern Coq (fp32_isFinite : fp32 -> Prop) */
/*@ Extern Coq (fp32_sub : fp32 -> fp32 -> fp32) */

int p000_has_close_elements(float *numbers, int numbers_size, float threshold)
/*@ With l
    Require
      0 <= numbers_size &&
      numbers_size < INT_MAX &&
      Zlength(l) == numbers_size &&
      FloatArray::full(numbers, numbers_size, l) &&
      fp32_isFinite(threshold) &&
      fp32(0.0) <= threshold &&
      (forall (i : Z),
        (0 <= i && i < numbers_size) =>
        fp32_isFinite(l[i])) &&
      (forall (i : Z) (j : Z),
        (0 <= i && i < numbers_size &&
         0 <= j && j < numbers_size) =>
        fp32_isFinite(fp32_sub(l[i], l[j])))
    Ensure
      FloatArray::full(numbers, numbers_size, l) &&
      ((__return == 1 &&
        (exists i, exists j,
          0 <= i && i < j && j < numbers_size &&
          ((l[i] <= l[j] &&
            fp32_sub(l[j], l[i]) < threshold) ||
           (l[j] <= l[i] &&
            fp32_sub(l[i], l[j]) < threshold))))
       ||
       (__return == 0 &&
        (forall (i : Z) (j : Z),
          (0 <= i && i < j && j < numbers_size) =>
          ((l[i] <= l[j] =>
            threshold <= fp32_sub(l[j], l[i])) &&
           (l[j] <= l[i] =>
            threshold <= fp32_sub(l[i], l[j]))))))
  */
{
  int i;
  int j;

  for (i = 0; i < numbers_size; ++i) {
    for (j = i + 1; j < numbers_size; ++j) {
      float diff;

      diff = numbers[i] - numbers[j];
      if (diff < 0.0f) {
        diff = -diff;
      }
      if (diff < threshold) {
        return 1;
      }
    }
  }

  return 0;
}
