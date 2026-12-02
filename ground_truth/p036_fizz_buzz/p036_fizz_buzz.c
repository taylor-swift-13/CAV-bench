/*
Return the number of times the digit 7 appears in integers less than n which are divisible by 11 or 13.
>>> fizz_buzz(50)
0
>>> fizz_buzz(78)
2
>>> fizz_buzz(79)
3
*/
#include "../../verification_stdlib.h"

/*@ Extern Coq (fizzbuzz_limit: Z -> Z)
               (fizzbuzz_upto: Z -> Z)
               (count_digit7: Z -> Z) */
/*@ Extern Coq (problem_36_spec_z: Z -> Z -> Prop) */
/*@ Import Coq Require Import p036_fizz_buzz */

int fizz_buzz(int n)
/*@ Require
        INT_MIN <= n && n <= INT_MAX && emp
    Ensure
        problem_36_spec_z(n@pre, __return) && emp
*/
{
    int count = 0;
    int i;
    int q;
    /*@ Inv
        0 <= i && i <= fizzbuzz_limit(n@pre) &&
        count == fizzbuzz_upto(i) &&
        0 <= count && count <= i * i
    */
    for (i = 0; i < n; i++)
    if (i % 11 == 0)
    {
        q = i;
        /*@ Inv
            i < n@pre &&
            0 <= i && i <= n@pre &&
            0 <= count &&
            i % 11 == 0 &&
            0 <= q &&
            count + count_digit7(q) == fizzbuzz_upto(i) + count_digit7(i) &&
            count + count_digit7(q) <= i * (i + 1)
        */
        while (q > 0)
        {
            if (q % 10 == 7) count += 1;
            q = q / 10;
        }
    }
    else if (i % 13 == 0)
    {
        q = i;
        /*@ Inv
            i < n@pre &&
            0 <= i && i <= n@pre &&
            0 <= count &&
            i % 13 == 0 &&
            i % 11 != 0 &&
            0 <= q &&
            count + count_digit7(q) == fizzbuzz_upto(i) + count_digit7(i) &&
            count + count_digit7(q) <= i * (i + 1)
        */
        while (q > 0)
        {
            if (q % 10 == 7) count += 1;
            q = q / 10;
        }
    }
    return count;
}
