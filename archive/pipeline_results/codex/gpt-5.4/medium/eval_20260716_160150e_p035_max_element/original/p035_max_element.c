#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

float p035_max_element(float* l, int l_size)
/*@ With (xs : list fp32)
    Require
      1 <= l_size &&
      Zlength(xs) == l_size &&
      FloatArray::full(l, l_size, xs)
    Ensure
      FloatArray::full(l, l_size, xs) &&
      (exists (i: Z), 0 <= i && i < l_size && __return == xs[i]) &&
      (forall (i: Z), (0 <= i && i < l_size) => xs[i] <= __return)
*/
{
  float max = l[0];
  for (int i = 1; i < l_size; i++)
    if (max < l[i]) max = l[i];
  return max;
}
