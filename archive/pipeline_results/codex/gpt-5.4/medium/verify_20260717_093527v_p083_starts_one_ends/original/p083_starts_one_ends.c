#include "verification_stdlib.h"

int p083_starts_one_ends(int n)
/*@ Require n <= 10
    Ensure
      (n@pre <= 0 && __return == 0) ||
      (n@pre == 1 && __return == 1) ||
      (n@pre == 2 && __return == 18) ||
      (n@pre == 3 && __return == 180) ||
      (n@pre == 4 && __return == 1800) ||
      (n@pre == 5 && __return == 18000) ||
      (n@pre == 6 && __return == 180000) ||
      (n@pre == 7 && __return == 1800000) ||
      (n@pre == 8 && __return == 18000000) ||
      (n@pre == 9 && __return == 180000000) ||
      (n@pre == 10 && __return == 1800000000)
*/
{
    if (n < 1) {
        return 0;
    }
    if (n == 1) {
        return 1;
    }
    int out = 18;
    for (int i = 2; i < n; i++) {
        out = out * 10;
    }
    return out;
}
