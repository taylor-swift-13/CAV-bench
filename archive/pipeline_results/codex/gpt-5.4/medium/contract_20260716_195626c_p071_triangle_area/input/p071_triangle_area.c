#include "verification_stdlib.h"

/*@ Import Coq Require Import p071_triangle_area */
/*@ Extern Coq
      (he_pow_spec : {A} -> A -> A -> A -> Prop)
      (triangle_area_result : {A} -> A -> A -> A -> A -> Prop)
 */

double he_external_pow(double x, double y)
/*@ Require emp
    Ensure
      he_pow_spec(x, y, __return) && emp
*/;

float p071_triangle_area(float a, float b, float c)
/*@ Require
      a == a && b == b && c == c && emp
    Ensure
      triangle_area_result(a@pre, b@pre, c@pre, __return) && emp
*/
{
    if (a + b <= c || a + c <= b || b + c <= a) {
        return -1;
    }

    float h = (a + b + c) / 2;
    float area;
    area = he_external_pow(h * (h - a) * (h - b) * (h - c), 0.5);
    return area;
}
