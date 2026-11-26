#include "verification_stdlib.h"

int p060_sum_to_n(int n)
/*@ Require
      0 <= n && n <= 46340
    Ensure
      __return == n * (n + 1) / 2
*/
{
    return n * (n + 1) / 2;
}
