#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

float p035_max_element(float* l, int l_size)
/*@ With (xs : list fp32)
    Require
      1 <= l_size && l_size <= INT_MAX &&
      Zlength(xs) == l_size &&
      FloatArray::full(l, l_size, xs)
    Ensure
      FloatArray::full(l, l_size, xs) &&
      (exists (k : Z),
         0 <= k && k < l_size &&
         __return == xs[k]) &&
      (forall (k : Z),
         (0 <= k && k < l_size) =>
         xs[k] <= __return)
*/
{
  float max = l[0];
  for (int i = 1; i < l_size; i++) {
    if (max < l[i]) {
      max = l[i];
    }
  }
  return max;
}
