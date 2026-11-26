/*@ Import Coq Require Import SimpleC.EE.humaneval.p075_is_multiply_prime */

#include "verification_stdlib.h"

/*@ Extern Coq
      (multiply_prime3 : Z -> Prop)
 */

int p075_is_multiply_prime(int a)
/*@ Require
      0 <= a && a < 100 && emp
    Ensure
      ((__return == 1 && multiply_prime3(a@pre)) ||
       (__return == 0 && (! multiply_prime3(a@pre)))) && emp
 */
{
    int num = 0;
    for (int i = 2; i * i <= a; i++) {
        while (a % i == 0 && a > i) {
            a = a / i;
            num += 1;
        }
    }
    if (num == 2) {
        return 1;
    }
    return 0;
}
