/*@ requires 0 <= n && n*n <= 2147483647;
    assigns \nothing;
    ensures (\result > 0 ? \result : 0) == n*n;
*/
int car_race_collision(int n)
{
    return n*n;
}
