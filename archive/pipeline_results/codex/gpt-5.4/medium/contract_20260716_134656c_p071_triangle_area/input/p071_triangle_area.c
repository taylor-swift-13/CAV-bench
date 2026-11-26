#include "verification_stdlib.h"

double he_external_pow(double x, double y)
/*@ Require emp &&
      fp64_isFinite(x) &&
      fp64_isFinite(y) &&
      fp64_eq(y, fp64(0.5)) &&
      fp64_le(fp64(0.0), x)
    Ensure emp &&
      fp64_isFinite(__return) &&
      fp64_le(fp64(0.0), __return) &&
      fp64_eq(fp64_mul(__return, __return), x)
*/;

float p071_triangle_area(float a, float b, float c)
/*@ Require emp &&
      fp32_isFinite(a) &&
      fp32_isFinite(b) &&
      fp32_isFinite(c) &&
      fp32_isFinite(fp32_add(a, b)) &&
      fp32_isFinite(fp32_add(a, c)) &&
      fp32_isFinite(fp32_add(b, c)) &&
      ((fp32_le(fp32_add(a, b), c) ||
        fp32_le(fp32_add(a, c), b) ||
        fp32_le(fp32_add(b, c), a)) ||
       (fp32_isFinite(fp32_add(fp32_add(a, b), c)) &&
        fp32_isFinite(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0))) &&
        fp32_isFinite(fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), a)) &&
        fp32_isFinite(fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), b)) &&
        fp32_isFinite(fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), c)) &&
        fp32_isFinite(
          fp32_mul(
            fp32_mul(
              fp32_mul(
                fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)),
              fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), a)),
              fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), b)),
            fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), c))) &&
        fp32_le(
          fp32(0.0),
          fp32_mul(
            fp32_mul(
              fp32_mul(
                fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)),
                fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), a)),
              fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), b)),
            fp32_sub(fp32_div(fp32_add(fp32_add(a, b), c), fp32(2.0)), c))))
    Ensure ((fp32_le(fp32_add(a, b), c) ||
             fp32_le(fp32_add(a, c), b) ||
             fp32_le(fp32_add(b, c), a)) &&
            __return == fp32(-1.0) &&
            emp) ||
           (fp32_gt(fp32_add(a, b), c) &&
            fp32_gt(fp32_add(a, c), b) &&
            fp32_gt(fp32_add(b, c), a) &&
            fp32_isFinite(__return) &&
            fp32_le(fp32(0.0), __return) &&
            emp)
*/
{
    if (a + b <= c || a + c <= b || b + c <= a) {
        return -1.0f;
    }

    float h = (a + b + c) / 2.0f;
    float area = he_external_pow(h * (h - a) * (h - b) * (h - c), 0.5);
    return area;
}
