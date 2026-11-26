#include "verification_stdlib.h"

/*@ Import Coq Require Import p049_modp */
/*@ Extern Coq (pow2_mod : Z -> Z -> Z) */

int p049_modp(int n, int p)
/*@ Require
      0 <= n && n <= INT_MAX &&
      1 < p && p <= INT_MAX && emp
    Ensure
      __return == pow2_mod(n, p) && emp
*/
{
    int out = 1;
    for (int i = 0; i < n; ++i) {
        out = (int)(((long long)out * 2LL) % (long long)p);
    }
    return out;
}
