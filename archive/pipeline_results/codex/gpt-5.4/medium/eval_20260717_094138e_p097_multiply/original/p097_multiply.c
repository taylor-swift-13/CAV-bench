#include "verification_stdlib.h"

/*@ Extern Coq (Zabs : Z -> Z) */

int p097_multiply(int a, int b)
/*@ Require
      INT_MIN < a && a <= INT_MAX &&
      INT_MIN < b && b <= INT_MAX &&
      emp
    Ensure
      __return == (Zabs(a) % 10) * (Zabs(b) % 10) &&
      emp
*/
{
    int ua = (a < 0) ? -a : a;
    int ub = (b < 0) ? -b : b;
    return (ua % 10) * (ub % 10);
}
