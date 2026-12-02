/*@ requires -2147483648 < x; assigns \nothing; ensures \result == (x < 0 ? -x : x);
*/
int abs(int x)
{
    if (x < 0) return -x;
    else return x;
}
/*@ requires -2147483648 < a && -2147483648 < b;
    assigns \nothing;
    ensures \result == ((a < 0 ? -a : a) % 10) * ((b < 0 ? -b : b) % 10);
*/
int multiply(int a, int b)
{
    return (abs(a)%10)*(abs(b)%10);
}
