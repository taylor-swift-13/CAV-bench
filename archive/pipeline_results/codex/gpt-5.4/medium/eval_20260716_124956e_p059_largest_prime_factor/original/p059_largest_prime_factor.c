#include "verification_stdlib.h"

/*@ Extern Coq (LargestPrimeFactor : Z -> Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p059_largest_prime_factor */

int p059_largest_prime_factor(int n)
/*@ Require
      1 < n && n <= 2147302921 && emp
    Ensure
      LargestPrimeFactor(n@pre, __return) && emp
 */
{
    for (int i = 2; i * i <= n; i++) {
        while (n % i == 0 && n > i) {
            n = n / i;
        }
    }
    return n;
}
