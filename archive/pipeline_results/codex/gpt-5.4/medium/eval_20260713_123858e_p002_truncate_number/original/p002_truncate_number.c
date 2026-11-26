#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (p002_truncate_number_spec : fp32 -> fp32 -> Prop) */

extern float floorf(float x);

float p002_truncate_number(float number)
  /*@ Require
        number == number &&
        0.0f <= number &&
        number < 3.4028235e38f && emp
      Ensure
        p002_truncate_number_spec(number, __return) && emp
   */
{
  return number - floorf(number);
}
