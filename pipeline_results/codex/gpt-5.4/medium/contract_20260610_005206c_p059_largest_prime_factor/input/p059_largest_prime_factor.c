#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p059_largest_prime_factor(int n)
/*@ Require
        1 < n &&
        n < 2147395600 &&
        emp
    Ensure
        1 < __return &&
        n@pre % __return == 0 &&
        (forall (d: Z), (2 <= d && d < __return) => __return % d != 0) &&
        (forall (p: Z),
            (1 < p &&
             n@pre % p == 0 &&
             (forall (d: Z), (2 <= d && d < p) => p % d != 0)) => p <= __return) &&
        emp
*/
{
    for (int i = 2; i * i <= n; i++)
        while (n % i == 0 && n > i)
            n = n / i;
    return n;
}
