#include "verification_stdlib.h"

int p031_is_prime(long long n)
/*@ Require emp
    Ensure
      ((__return == 1 &&
        2 <= n &&
        (forall (d: Z), (2 <= d && d < n) => n % d != 0)) ||
       (__return == 0 &&
        (n < 2 ||
         exists (d: Z), 2 <= d && d < n && n % d == 0))) &&
      emp
*/
{
    if (n < 2) {
        return 0;
    }
    for (long long i = 2; i <= n / i; ++i) {
        if (n % i == 0) {
            return 0;
        }
    }
    return 1;
}
