#include "verification_stdlib.h"

/*@ Import Coq Require Import p071_triangle_area. */
/*@ Extern Coq
      (he_pow_spec : fp64 -> fp64 -> fp64 -> Prop)
      (triangle_result : fp32 -> fp32 -> fp32 -> fp32 -> Prop)
 */

double he_external_pow(double x, double y)
/*@ Require emp
    Ensure he_pow_spec(x, y, __return)
*/;

float p071_triangle_area(float a, float b, float c)
/*@ Require emp
    Ensure triangle_result(a, b, c, __return) && emp
*/
{
    if (a + b <= c || a + c <= b || b + c <= a) {
        return -1.0f;
    }

    float h = (a + b + c) / 2.0f;
    float area;
    area = he_external_pow(h * (h - a) * (h - b) * (h - c), 0.5);
    return area;
}
