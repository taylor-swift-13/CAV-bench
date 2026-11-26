/*
Given a positive integer n, return the count of the numbers of n-digit
positive integers that start or end with 1.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_83_pre: Z -> Prop)
               (problem_83_spec: Z -> Z -> Prop) */
/*@ Import Coq Require Import p083_starts_one_ends */

int p083_starts_one_ends(int n)
/*@ Require
        problem_83_pre(n)
    Ensure
        problem_83_spec(n, __return) && emp
*/
{
    if (n < 1) return 0;
    if (n == 1) return 1;
    int out = 18;
    for (int i = 2; i < n; i++)
        out = out * 10;
    return out;
}
