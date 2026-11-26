#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p002_truncate_number */
/*@ Extern Coq (truncate_number_pre : fp32 -> Prop)
               (truncate_number_spec : fp32 -> fp32 -> Prop)
*/

float p002_truncate_number(float number)
  /*@ Require
        truncate_number_pre(number) && emp
      Ensure
        truncate_number_spec(number, __return) && emp
   */
{
  return number - (float)((int)number);
}
