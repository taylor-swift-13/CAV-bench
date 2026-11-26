#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

float p035_max_element(float* l, int l_size)
/*@ With (xs : list fp32)
    Require
      0 < l_size && l_size < INT_MAX &&
      Zlength(xs) == l_size &&
      FloatArray::full(l, l_size, xs)
    Ensure
      FloatArray::full(l, l_size, xs) &&
      (exists i, 0 <= i && i < l_size && __return == xs[i])
*/
{
  float max = -10000.0f;
  for (int i = 0; i < l_size; i++) {
    if (max < l[i]) {
      max = l[i];
    }
  }
  return max;
}
