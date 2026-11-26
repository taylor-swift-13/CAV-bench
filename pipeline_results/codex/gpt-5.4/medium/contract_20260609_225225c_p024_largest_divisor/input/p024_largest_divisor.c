/*
For a given number n, find the largest number that divides n evenly, smaller than n
>>> p024_largest_divisor(15)
5
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p024_largest_divisor(int n)
/*@ With n0
    Require
        n == n0 &&
        1 < n0 && n0 < 2147395600
    Ensure
        1 <= __return && __return < n0 &&
        n0 % __return == 0 &&
        (forall (d: Z), (1 <= d && d < n0 && n0 % d == 0) => d <= __return)
*/
{
    for (int i = 2; i * i <= n; i++)
        if (n % i == 0) return n / i;
    return 1;
}
