#include "verification_stdlib.h"
#include "verification_list.h"

float floorf(float x);

float p002_truncate_number(float number)
/*@ Require
      0.0f <= number &&
      number <= 3.4028235e38f &&
      emp
    Ensure
      0.0f <= __return &&
      __return < 1.0f &&
      __return <= number &&
      number < __return + 1.0f &&
      emp
 */
{
    return number - floorf(number);
}
