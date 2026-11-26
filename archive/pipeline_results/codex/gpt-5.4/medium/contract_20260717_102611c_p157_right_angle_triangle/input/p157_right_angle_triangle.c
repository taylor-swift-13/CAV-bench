#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p157_right_angle_triangle(float a, float b, float c)
/*@ Require emp &&
      fp32_isFinite(a) &&
      fp32_isFinite(b) &&
      fp32_isFinite(c) &&
      fp32_isFinite(fp32_mul(a, a)) &&
      fp32_isFinite(fp32_mul(b, b)) &&
      fp32_isFinite(fp32_mul(c, c)) &&
      fp32_isFinite(fp32_add(fp32_mul(a, a), fp32_mul(b, b))) &&
      fp32_isFinite(fp32_add(fp32_mul(a, a), fp32_mul(c, c))) &&
      fp32_isFinite(fp32_add(fp32_mul(b, b), fp32_mul(c, c))) &&
      fp32_isFinite(fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(b, b)), fp32_mul(c, c))) &&
      fp32_isFinite(fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(c, c)), fp32_mul(b, b))) &&
      fp32_isFinite(fp32_sub(fp32_add(fp32_mul(b, b), fp32_mul(c, c)), fp32_mul(a, a)))
    Ensure
      0 <= __return && __return <= 1 &&
      (__return == 1 =>
        ((fp32_LT(fp32_neg(fp32(0.0001)), fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(b, b)), fp32_mul(c, c))) &&
          fp32_LT(fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(b, b)), fp32_mul(c, c)), fp32(0.0001))) ||
         (fp32_LT(fp32_neg(fp32(0.0001)), fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(c, c)), fp32_mul(b, b))) &&
          fp32_LT(fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(c, c)), fp32_mul(b, b)), fp32(0.0001))) ||
         (fp32_LT(fp32_neg(fp32(0.0001)), fp32_sub(fp32_add(fp32_mul(b, b), fp32_mul(c, c)), fp32_mul(a, a))) &&
          fp32_LT(fp32_sub(fp32_add(fp32_mul(b, b), fp32_mul(c, c)), fp32_mul(a, a)), fp32(0.0001)))) &&
      (__return == 0 =>
        (! (fp32_LT(fp32_neg(fp32(0.0001)), fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(b, b)), fp32_mul(c, c))) &&
            fp32_LT(fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(b, b)), fp32_mul(c, c)), fp32(0.0001)))) &&
        (! (fp32_LT(fp32_neg(fp32(0.0001)), fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(c, c)), fp32_mul(b, b))) &&
            fp32_LT(fp32_sub(fp32_add(fp32_mul(a, a), fp32_mul(c, c)), fp32_mul(b, b)), fp32(0.0001)))) &&
        (! (fp32_LT(fp32_neg(fp32(0.0001)), fp32_sub(fp32_add(fp32_mul(b, b), fp32_mul(c, c)), fp32_mul(a, a))) &&
            fp32_LT(fp32_sub(fp32_add(fp32_mul(b, b), fp32_mul(c, c)), fp32_mul(a, a)), fp32(0.0001)))) &&
      emp
  */
{
  float aa = a * a;
  float bb = b * b;
  float cc = c * c;
  float eps = 1e-4f;
  float d1 = aa + bb - cc;
  float d2 = aa + cc - bb;
  float d3 = bb + cc - aa;

  if ((-eps < d1 && d1 < eps) ||
      (-eps < d2 && d2 < eps) ||
      (-eps < d3 && d3 < eps)) {
    return 1;
  }
  return 0;
}
