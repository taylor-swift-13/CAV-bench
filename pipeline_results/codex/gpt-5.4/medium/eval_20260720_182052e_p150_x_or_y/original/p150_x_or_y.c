/*
A simple program which should return the value of x if n is
a prime number and should return the value of y otherwise.

Examples:
for p150_x_or_y(7, 34, 12) == 34
for p150_x_or_y(15, 8, 5) == 5
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (IsPrime : Z -> Prop) */
/*@ Extern Coq (NotPrime : Z -> Prop) */
/*@ Import Coq Require Import p150_x_or_y */

int p150_x_or_y(int n, int x, int y)
/*@ With (n0 : Z) (x0 : Z) (y0 : Z)
    Require
        n == n0 &&
        x == x0 &&
        y == y0
    Ensure
        ((IsPrime(n0) && __return == x0) ||
         (NotPrime(n0) && __return == y0))
*/
{
    int isp = 1;
    if (n < 2) {
        isp = 0;
    }

    for (int i = 2; i <= n / i; ++i) {
        if (n % i == 0) {
            isp = 0;
        }
    }

    if (isp) {
        return x;
    }
    return y;
}
