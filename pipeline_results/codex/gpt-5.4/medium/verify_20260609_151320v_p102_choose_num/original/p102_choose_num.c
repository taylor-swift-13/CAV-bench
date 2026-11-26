/*
This function takes two positive numbers x && y && returns the
biggest even integer number that is in the range [x, y] inclusive. If
there's no such number, then the function should return -1.

For example:
p102_choose_num(12, 15) = 14
p102_choose_num(13, 12) = -1
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p102_choose_num(int x, int y)
/*@ With (x0: Z) (y0: Z)
    Require
        x == x0 && y == y0 &&
        0 < x0 && x0 <= INT_MAX &&
        0 < y0 && y0 <= INT_MAX &&
        emp
    Ensure
        ((__return == -1 &&
          (forall (k: Z), (x0 <= k && k <= y0) => k % 2 != 0)) ||
         (x0 <= __return && __return <= y0 &&
          __return % 2 == 0 &&
          y0 < __return + 2)) &&
        emp
*/
{
    if (y < x) return -1;
    if (y == x && y % 2 == 1) return -1;
    if (y % 2 == 1) return y - 1;
    return y;
}
