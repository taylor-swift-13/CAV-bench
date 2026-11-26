#include "verification_stdlib.h"

int p024_largest_divisor(int n)
/*@ Require 2 <= n
    Ensure 1 <= __return && __return < n@pre &&
           (exists k, n@pre == __return * k) &&
           (forall (d : Z),
             (1 <= d && d < n@pre && (exists k, n@pre == d * k)) => d <= __return)
*/
{
    for (int i = 2; i <= n / i; ++i) {
        if (n % i == 0) {
            return n / i;
        }
    }
    return 1;
}
