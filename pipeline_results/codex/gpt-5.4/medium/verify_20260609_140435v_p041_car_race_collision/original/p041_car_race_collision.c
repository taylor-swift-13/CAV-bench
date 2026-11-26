/*
Count the number of collisions between n left-to-right cars and n
right-to-left cars. Each pair collides exactly once, so the result is n * n.
*/
#include "verification_stdlib.h"

int p041_car_race_collision(int n)
/*@ Require
        0 <= n && n <= 46340 && emp
    Ensure
        __return == n@pre * n@pre && emp
*/
{
    return n * n;
}
