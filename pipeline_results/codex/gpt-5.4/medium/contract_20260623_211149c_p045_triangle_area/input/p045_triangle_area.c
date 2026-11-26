#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

float p045_triangle_area(float a, float h)
/*@ Require
      0.0f <= a &&
      0.0f <= h &&
      a * h == a * h && emp
    Ensure
      __return == (a * h) * 0.5f && emp
*/
{
  return (a * h) * 0.5;
}
