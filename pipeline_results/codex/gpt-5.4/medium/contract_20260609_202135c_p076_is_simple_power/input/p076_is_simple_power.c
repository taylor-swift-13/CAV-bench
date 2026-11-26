/*
Return 1 exactly when x is a simple power of n, i.e. when x = n^k for some
nonnegative integer k.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_76_pre: Z -> Z -> Prop) */
/*@ Extern Coq (problem_76_spec: Z -> Z -> Z -> Prop) */
/*@ Import Coq Require Import p076_is_simple_power */

int p076_is_simple_power(int x, int n)
/*@ Require
        problem_76_pre(x, n) &&
        1 <= x && x <= INT_MAX &&
        1 <= n && n <= INT_MAX && emp
    Ensure
        problem_76_spec(x@pre, n@pre, __return) && emp
*/
{
    int p = 1;
    int count = 0;

    while (p <= x && count < 100)
    {
        if (p == x) return 1;
        if (n == 1) return 0;
        if (p > x / n) return 0;
        p = p * n;
        count += 1;
    }
    return 0;
}
