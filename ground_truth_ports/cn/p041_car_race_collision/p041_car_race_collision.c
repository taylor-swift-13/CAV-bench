int car_race_collision(int n)
/*@ requires 0 <= n && 0 <= n*n && n*n <= 2147483647;
    ensures (return > 0 ? return : 0) == n * n;
@*/
{
    return n*n;
}
