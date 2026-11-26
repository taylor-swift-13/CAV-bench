/*
Return true if a given number is prime, and false otherwise.
>>> p031_is_prime(6)
false
>>> p031_is_prime(101)
true
>>> p031_is_prime(11)
true
>>> p031_is_prime(13441)
true
>>> p031_is_prime(61)
true
>>> p031_is_prime(4)
false
>>> p031_is_prime(1)
false
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef int bool;

/*@ Extern Coq (problem_31_pre: Z -> Prop) */
/*@ Extern Coq (problem_31_spec: Z -> bool -> Prop) */
/*@ Extern Coq (true: bool) (false: bool) */
/*@ Import Coq Require Import p031_is_prime */

bool p031_is_prime(long long n)
/*@ Require
        problem_31_pre(n) &&
        emp
    Ensure
        (((__return != 0) && problem_31_spec(n@pre, true)) ||
         ((__return == 0) && problem_31_spec(n@pre, false))) &&
        emp
*/
{
    if (n < 2) return 0;
    for (long long i = 2; i * i <= n; i++)
        if (n % i == 0) return 0;
    return 1;
}
