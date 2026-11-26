/*
Return the n-th Fibonacci number that is also prime.
>>> p039_prime_fib(1)
2
>>> p039_prime_fib(2)
3
>>> p039_prime_fib(3)
5
>>> p039_prime_fib(4)
13
>>> p039_prime_fib(5)
89
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_39_spec : Z -> Z -> Prop) */
/*@ Import Coq Require Import p039_prime_fib */

int p039_prime_fib(int n)
/*@ With (n0 : Z)
    Require
        n == n0 &&
        1 <= n0 &&
        n0 <= 10
    Ensure
        problem_39_spec(n0, __return)
*/
{
    int f1, f2, m;
    f1 = 1;
    f2 = 2;
    int count = 0;
    while (count < n)
    {
        f1 = f1 + f2;
        m = f1;
        f1 = f2;
        f2 = m;
        bool isprime = true;
        for (int w = 2; w * w <= f1; w++)
            if (f1 % w == 0)
            {
                isprime = false;
                break;
            }
        if (isprime) count += 1;
        if (count == n) return f1;
    }
}
