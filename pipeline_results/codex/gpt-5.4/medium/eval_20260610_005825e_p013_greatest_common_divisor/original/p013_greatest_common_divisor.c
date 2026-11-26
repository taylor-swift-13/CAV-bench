/*
Return a greatest common divisor of two integers a && b
>>> p013_greatest_common_divisor(3, 5)
1
>>> p013_greatest_common_divisor(25, 15)
5
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p013_greatest_common_divisor(int a, int b)
/*@ With a0 b0
    Require
        a == a0 &&
        b == b0 &&
        0 < a0 &&
        0 < b0
    Ensure
        1 <= __return &&
        a0 % __return == 0 &&
        b0 % __return == 0 &&
        (forall (d: Z),
            (1 <= d && a0 % d == 0 && b0 % d == 0) =>
            d <= __return)
*/
{
    int out, m;
    while (1) {
        if (a < b) {
            m = a;
            a = b;
            b = m;
        }
        a = a % b;
        if (a == 0) return b;
    }
}
