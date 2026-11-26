#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

float p035_max_element(float* l, int l_size)
/*@ With xs
    Require
      1 <= l_size &&
      Zlength(xs) == l_size &&
      FloatArray::full(l, l_size, xs)
    Ensure
      exists i,
        0 <= i && i < l_size &&
        __return == xs[i] &&
        (forall (j : Z), (0 <= j && j < l_size) => (xs[j] <= __return)) &&
        FloatArray::full(l, l_size, xs)
*/
{
  float max = l[0];
  for (int i = 1; i < l_size; ++i) {
    if (max < l[i]) {
      max = l[i];
    }
  }
  return max;
}
