#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
      (FloatArrayModel : Z -> Z -> list fp32 -> Prop)
      (DerivativeCoeffs : list fp32 -> list fp32 -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p062_derivative */

void *malloc(unsigned long size)
/*@ Require emp
    Ensure (__return == 0 && emp) ||
           (__return != 0 && emp)
*/;

typedef struct {
    float* data;
    int size;
} FloatArray;

FloatArray p062_derivative(const float* xs, int xs_size)
/*@ With (coeffs : list fp32)
    Require
      FloatArrayModel(xs, xs_size, coeffs) &&
      0 <= xs_size && xs_size <= 536870912
    Ensure
      FloatArrayModel(xs, xs_size, coeffs)
*/
{
    FloatArray out = {0};
    out.size = xs_size > 0 ? xs_size - 1 : 0;
    out.data = (float*)malloc((unsigned long)out.size * sizeof(float));
    if (out.data == ((void *)0) && out.size > 0) {
        out.size = 0;
        return out;
    }
    for (int i = 1; i < xs_size; ++i) {
        out.data[i - 1] = (float)i * xs[i];
    }
    return out;
}
