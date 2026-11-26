#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.humaneval.p032_find_zero */

/*@ Extern Coq
      (fp64 :: *)
      (he_newton_tol : fp64)
      (he_pow_spec : fp64 -> fp64 -> fp64 -> Prop)
      (he_fabs_spec : fp64 -> fp64 -> Prop)
      (he_poly_value : list Z -> fp64 -> fp64 -> Prop)
      (he_poly_within_tol : list Z -> fp64 -> fp64 -> Prop)
      (he_has_real_root : list Z -> Prop)
      (he_newton_safe_from_zero : list Z -> Prop)
 */

double he_external_pow(double x, double y)
/*@ Require emp
    Ensure he_pow_spec(x, y, __return)
*/;

double he_external_fabs(double x)
/*@ Require emp
    Ensure he_fabs_spec(x, __return)
*/;

double poly(int* xs, int xs_size, double x)
/*@ With (coeffs : list Z)
    Require
      0 <= xs_size && xs_size <= INT_MAX &&
      Zlength(coeffs) == xs_size &&
      IntArray::full(xs, xs_size, coeffs)
    Ensure
      he_poly_value(coeffs, x, __return) &&
      IntArray::full(xs, xs_size, coeffs)
*/
{
    double sum = 0;
    int i;

    for (i = 0; i < xs_size; i++) {
        sum += xs[i] * he_external_pow(x, i);
    }

    return sum;
}

double p032_find_zero(int* xs, int xs_size)
/*@ With (coeffs : list Z)
    Require
      2 <= xs_size && xs_size <= INT_MAX &&
      xs_size % 2 == 0 &&
      Zlength(coeffs) == xs_size &&
      coeffs[xs_size - 1] != 0 &&
      he_has_real_root(coeffs) &&
      he_newton_safe_from_zero(coeffs) &&
      IntArray::full(xs, xs_size, coeffs)
    Ensure
      he_poly_within_tol(coeffs, __return, he_newton_tol) &&
      IntArray::full(xs, xs_size, coeffs)
*/
{
    double ans = 0;
    double value;

    value = poly(xs, xs_size, ans);
    while (he_external_fabs(value) > 1e-6) {
        double driv = 0;
        int i;

        for (i = 1; i < xs_size; i++) {
            driv += xs[i] * he_external_pow(ans, i - 1) * i;
        }
        ans = ans - value / driv;
        value = poly(xs, xs_size, ans);
    }

    return ans;
}
