#include "verification_stdlib.h"

float p002_truncate_number(float number)
/*@ Require
      emp &&
      fp32_isFinite(number) &&
      fp32(0.0) <= number &&
      number < Z_to_fp32(16777216)
    Ensure
      emp &&
      exists (int_part : Z),
        0 <= int_part &&
        number == fp32_add(Z_to_fp32(int_part), __return) &&
        fp32(0.0) <= __return &&
        __return < fp32(1.0)
 */
{
    return number - (float)((int)number);
}
