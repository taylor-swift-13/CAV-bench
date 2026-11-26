#include "verification_stdlib.h"

/*@ Extern Coq
      (prime : Z -> Prop)
      (LargestPrimeFactor : Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p059_largest_prime_factor */

int p059_largest_prime_factor(int n)
/*@ Require
      2 <= n && n <= 2147395599 &&
      (! prime(n)) &&
      (exists p, LargestPrimeFactor(n, p)) &&
      emp
    Ensure
      LargestPrimeFactor(n@pre, __return) &&
      emp
 */
{
    for (int i = 2; i * i <= n; i++) {
        while (n % i == 0 && n > i) {
            n = n / i;
        }
    }
    return n;
}
