#include "verification_stdlib.h"

/*@ Import Coq Require Import p075_is_multiply_prime */
/*@ Extern Coq (multiply_prime_result : Z -> Z -> Prop) */

int p075_is_multiply_prime(int a)
/*@ Require
      0 <= a && a < 100 && emp
    Ensure
      multiply_prime_result(a@pre, __return) && emp
 */
{
    int num = 0;
    for (int i = 2; i * i <= a; i++)
        while (a % i == 0 && a > i)
        {
            a = a / i;
            num += 1;
        }
    return num == 2;
}
