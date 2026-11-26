#include "verification_stdlib.h"

int p053_add(int x, int y)
/*@ Require
        INT_MIN <= x && x <= INT_MAX &&
        INT_MIN <= y && y <= INT_MAX &&
        INT_MIN <= x + y && x + y <= INT_MAX &&
        emp
    Ensure
        __return == x@pre + y@pre && emp
*/
{
    return x + y;
}
