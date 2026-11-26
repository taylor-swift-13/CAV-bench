#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

float floorf(float x);

float p002_truncate_number(float number)
/*@ Require
      emp
    Ensure
      emp
*/
{
    return number - floorf(number);
}
