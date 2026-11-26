/*
The Brazilian factorial is defined as:
brazilian_factorial(n) = n! * (n-1)! * (n-2)! * ... * 1!
where n > 0

For example:
>>> p139_special_factorial(4)
288

The function will receive an integer as input && should return the special
factorial of this integer.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (factorial: Z -> Z)
               (bfact_coq: Z -> Z)
               (problem_139_pre: Z -> Prop)
               (problem_139_spec: Z -> Z -> Prop) */
/*@ Import Coq Require Import p139_special_factorial */

long long p139_special_factorial(int n)
/*@ Require
        problem_139_pre(n) && emp
    Ensure
        problem_139_spec(n, __return) && emp
*/
{
    long long fact = 1;
    long long bfact = 1;
    int i;

    for (i = 1; i <= n; i++)
    {
        fact = fact * i;
        bfact = bfact * fact;
    }
    return bfact;
}
