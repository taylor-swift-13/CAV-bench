#include "verification_stdlib.h"

/*@ Extern Coq (total_seven_count_below : Z -> Z) */

/*@ Import Coq Require Import SimpleC.EE.humaneval.p036_fizz_buzz */

int p036_fizz_buzz(int n)
/*@ Require 0 <= n && n <= 1000000000
    Ensure __return == total_seven_count_below(n)
*/
{
    int count = 0;
    for (int i = 0; i < n; i++)
        if (i % 11 == 0 || i % 13 == 0)
        {
            int q = i;
            while (q > 0)
            {
                if (q % 10 == 7) count += 1;
                q = q / 10;
            }
        }
    return count;
}
