#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p060_sum_to_n(int n)
/*@ Require
      1 <= n && n <= 65535 && emp
    Ensure
      __return == n * (n + 1) / 2 && emp
*/
{
    return n * (n + 1) / 2;
}
