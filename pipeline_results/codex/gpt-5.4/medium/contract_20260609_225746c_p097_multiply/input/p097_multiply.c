/*
Complete the function that takes two integers && returns
the product of their unit digits.
Assume the input is always valid.
Examples:
p097_multiply(148, 412) should return 16.
p097_multiply(19, 28) should return 72.
p097_multiply(2020, 1851) should return 0.
p097_multiply(14,-15) should return 20.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (he_abs_spec: Z -> Z -> Prop)
               (problem_97_spec: Z -> Z -> Z -> Prop) */
/*@ Import Coq Require Import p097_multiply */

int abs(int x)
/*@ Require INT_MIN < x && x <= INT_MAX
    Ensure he_abs_spec(x, __return)
*/;

int p097_multiply(int a, int b)
/*@ Require
        INT_MIN < a && a <= INT_MAX &&
        INT_MIN < b && b <= INT_MAX
    Ensure
        problem_97_spec(a, b, __return)
*/
{
    return (abs(a) % 10) * (abs(b) % 10);
}
