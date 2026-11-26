#include "verification_stdlib.h"
#include "float_array_def.h"

/*@ Extern Coq
      (he_round_spec : fp64 -> Z -> Prop)
      (p151_double_the_difference_pre : list fp32 -> Prop)
      (p151_double_the_difference_spec : list fp32 -> Z -> Prop)
 */
/*@ Import Coq Require Import humaneval.p151_double_the_difference */

int he_external_round(double x)
/*@ Require emp
    Ensure he_round_spec(x, __return)
*/;

long long p151_double_the_difference(float* lst, int lst_size)
/*@ With l
    Require
      0 <= lst_size &&
      Zlength(l) == lst_size &&
      FloatArray::full(lst, lst_size, l) &&
      p151_double_the_difference_pre(l)
    Ensure
      p151_double_the_difference_spec(l, __return) &&
      FloatArray::full(lst, lst_size, l)
*/
{
  long long sum = 0;
  for (int i = 0; i < lst_size; ++i) {
    int rounded = he_external_round(lst[i]);
    if (lst[i] - rounded < 1e-4f) {
      if (lst[i] > 0.0f && rounded % 2 == 1) {
        sum += rounded * rounded;
      }
    }
  }
  return sum;
}
