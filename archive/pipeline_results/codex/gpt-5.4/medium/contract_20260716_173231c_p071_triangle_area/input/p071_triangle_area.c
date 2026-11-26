#include "verification_stdlib.h"

double he_external_pow(double x, double y)
/*@ Require emp
    Ensure emp
*/;

float p071_triangle_area(float a, float b, float c)
/*@ Require emp
    Ensure
      (((a + b > c && a + c > b && b + c > a) &&
        __return * __return ==
          ((a + b + c) / 2.0f) *
          (((a + b + c) / 2.0f) - a) *
          (((a + b + c) / 2.0f) - b) *
          (((a + b + c) / 2.0f) - c) &&
        0.0f <= __return) ||
       ((a + b <= c || a + c <= b || b + c <= a) &&
        __return == -1.0f)) && emp
 */
{
    if (a + b <= c || a + c <= b || b + c <= a) {
        return -1.0f;
    }

    float h = (a + b + c) / 2.0f;
    float area = he_external_pow(h * (h - a) * (h - b) * (h - c), 0.5);
    return area;
}
