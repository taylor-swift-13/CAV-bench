#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p062_derivative */
/*@ Extern Coq (float_array : Z -> Z -> list Z -> Assertion)
               (poly_derivative_coeffs : list Z -> list Z -> Prop)
*/

typedef struct {
    float* data;
    int size;
} FloatArray;

float *malloc_float_array(int size)
/*@ With l
    Require 0 <= size && size <= INT_MAX && emp
    Ensure (size@pre > 0 && __return == 0) ||
           float_array(__return, size@pre, l)
*/;

FloatArray p062_derivative(const float* xs, int xs_size)
/*@ With coeffs
    Require 0 <= xs_size && xs_size <= INT_MAX &&
            float_array(xs, xs_size, coeffs)
    Ensure float_array(xs, xs_size, coeffs) &&
           ((xs_size@pre <= 1 &&
             __return -> size == 0 &&
             exists deriv,
               deriv == nil &&
               poly_derivative_coeffs(coeffs, deriv) &&
               float_array(__return -> data, 0, deriv)) ||
            (1 < xs_size@pre &&
             ((__return -> size == 0 && __return -> data == 0) ||
              (__return -> size == xs_size@pre - 1 &&
               __return -> data != 0 &&
               exists deriv,
                 poly_derivative_coeffs(coeffs, deriv) &&
                 float_array(__return -> data, __return -> size, deriv)))))
*/
{
    FloatArray out;
    out.size = xs_size > 0 ? xs_size - 1 : 0;
    out.data = malloc_float_array(out.size);
    if (out.data == 0 && out.size > 0) {
        out.size = 0;
        return out;
    }
    for (int i = 1; i < xs_size; ++i) {
        out.data[i - 1] = (float)i * xs[i];
    }
    return out;
}
