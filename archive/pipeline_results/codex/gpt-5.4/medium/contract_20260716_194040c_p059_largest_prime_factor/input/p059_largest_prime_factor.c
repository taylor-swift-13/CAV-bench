#include "verification_stdlib.h"

int p059_largest_prime_factor(int n)
/*@ Require
      1 < n &&
      n <= 2147395600 &&
      (exists p, 2 <= p && p < n && n % p == 0) &&
      emp
    Ensure
      1 < __return &&
      __return <= n &&
      n % __return == 0 &&
      (forall (d : Z), (2 <= d && d < __return) => __return % d != 0) &&
      (forall (p : Z),
        (2 <= p &&
         p <= n &&
         n % p == 0 &&
         (forall (d : Z), (2 <= d && d < p) => p % d != 0)) =>
        p <= __return) &&
      emp
 */
{
    for (int i = 2; i * i <= n; i++)
        while (n % i == 0 && n > i)
            n = n / i;
    return n;
}
