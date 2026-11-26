/*
Write a function that returns true if the given number is the multiplication of 3 prime numbers
&& false otherwise.
Knowing that (a) is less then 100.
Example:
p075_is_multiply_prime(30) == true
30 = 2 * 3 * 5
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_75_pre: Z -> Prop)
               (problem_75_spec: Z -> bool -> Prop)
               (true: bool) (false: bool) */
/*@ Import Coq Require Import p075_is_multiply_prime */

int p075_is_multiply_prime(int a)
/*@ Require
        problem_75_pre(a)
    Ensure
        (((__return != 0) && problem_75_spec(a@pre, true)) ||
         ((__return == 0) && problem_75_spec(a@pre, false))) &&
        emp
*/
{
    int num = 0;
    for (int i = 2; i * i <= a; i++)
    while (a % i == 0 && a > i)
    {
        a = a / i;
        num += 1;
    }
    if (num == 2) return 1;
    return 0;
}
