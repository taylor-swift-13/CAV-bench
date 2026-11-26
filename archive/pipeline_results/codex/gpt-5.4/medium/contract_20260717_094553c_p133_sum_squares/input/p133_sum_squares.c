#include "verification_stdlib.h"
#include "float_array_def.h"

/*@ Extern Coq
      (he_ceil_spec : fp64 -> Z -> Prop)
      (p133_sum_squares_pre : list fp32 -> Prop)
      (p133_sum_squares_spec : list fp32 -> Z -> Prop)
 */
/*@ Import Coq Require Import humaneval.p133_sum_squares */

int he_external_ceil(double x)
/*@ Require emp
    Ensure he_ceil_spec(x, __return)
*/;

int p133_sum_squares(float* lst, int lst_size)
/*@ With l
    Require
      0 <= lst_size &&
      Zlength(l) == lst_size &&
      FloatArray::full(lst, lst_size, l) &&
      p133_sum_squares_pre(l)
    Ensure
      p133_sum_squares_spec(l, __return) &&
      FloatArray::full(lst, lst_size, l)
*/
{
  int sum = 0;
  for (int i = 0; i < lst_size; ++i) {
    sum += he_external_ceil(lst[i]) * he_external_ceil(lst[i]);
  }
  return sum;
}
