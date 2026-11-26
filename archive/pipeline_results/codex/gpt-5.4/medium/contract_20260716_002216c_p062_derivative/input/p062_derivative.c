#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

/*@ Import Coq Require Import p062_derivative */
/*@ Extern Coq (DerivativeCoeffs : list fp32 -> list fp32 -> Prop) */

typedef struct {
    float* data;
    int size;
} FloatArray;

FloatArray p062_derivative(const float* xs, int xs_size)
/*@ With (coeffs : list fp32) (deriv : list fp32)
    Require
      0 <= xs_size &&
      xs_size <= 16777217 &&
      Zlength(coeffs) == xs_size &&
      FloatArray::full(xs, xs_size, coeffs)
    Ensure
      FloatArray::full(xs, xs_size, coeffs) &&
      DerivativeCoeffs(coeffs, deriv) &&
      ((xs_size <= 1 && Zlength(deriv) == 0) ||
       (1 < xs_size && Zlength(deriv) == xs_size - 1))
*/
{
    FloatArray out;
    out.size = xs_size > 0 ? xs_size - 1 : 0;
    out.data = (float*)malloc((size_t)out.size * sizeof(float));
    if (out.data == NULL && out.size > 0) {
        out.size = 0;
        return out;
    }
    for (int i = 1; i < xs_size; i++) {
        out.data[i - 1] = i * xs[i];
    }
    return out;
}
