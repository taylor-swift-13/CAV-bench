#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import humaneval.p059_largest_prime_factor */

/*@ Extern Coq
      (prime : Z -> Prop)
      (LargestPrimeFactor : Z -> Z -> Prop)
 */

int p059_largest_prime_factor(int n)
/*@ Require
      1 < n && n <= INT_MAX && (! prime(n)) && emp
    Ensure
      LargestPrimeFactor(n@pre, __return) && emp
 */
{
    for (int i = 2; i * i <= n; i++)
        while (n % i == 0 && n > i)
            n = n / i;
    return n;
}
