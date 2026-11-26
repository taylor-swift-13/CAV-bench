#include "verification_stdlib.h"

int p059_largest_prime_factor(int n)
/*@ Require
      2 <= n && emp
    Ensure
      2 <= __return &&
      __return <= n@pre &&
      n@pre % __return == 0 &&
      (forall (d: Z), (2 <= d && d < __return) => __return % d != 0) &&
      (forall (p: Z),
        (2 <= p && p <= n@pre &&
         n@pre % p == 0 &&
         (forall (d: Z), (2 <= d && d < p) => p % d != 0)) =>
        p <= __return) &&
      emp
 */
{
    for (int i = 2; i <= n / i; i++) {
        while (n % i == 0 && n > i) {
            n = n / i;
        }
    }
    return n;
}
