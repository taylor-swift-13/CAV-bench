#include "verification_stdlib.h"

float p045_triangle_area(float a, float h)
/*@ Require
      0.0f <= a && 0.0f <= h
    Ensure
      __return == (a * h) * 0.5f
*/
{
    return (a * h) * 0.5f;
}
