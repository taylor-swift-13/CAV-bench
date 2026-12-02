int abs(int x)
/*@ requires -2147483648 < x; ensures return == (x < 0 ? -x : x);
@*/
{
    if (x < 0) return -x;
    else return x;
}
int multiply(int a, int b)
/*@ requires -2147483648 < a && -2147483648 < b;
    ensures return == mod((a < 0 ? -a : a),10) * mod((b < 0 ? -b : b),10);
@*/
{
    return (abs(a)%10)*(abs(b)%10);
}
