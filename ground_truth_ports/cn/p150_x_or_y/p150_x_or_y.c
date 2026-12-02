/*@ function [rec] (boolean) no_factor_from(integer v, integer d) {
    d > v/d ? true : rem(v,d) != 0 && no_factor_from(v,d+1)
} @*/
int p150_x_or_y(int n, int x, int y)
/*@ requires 2 <= n;
    ensures return == (no_factor_from(n,2) ? x : y);
@*/
{
    int isp=1;
    if (n<2) isp=0;
    int i;
     
    for (i=2;i<=n/i;i++)
    /*@ inv {n} unchanged; {x} unchanged; {y} unchanged; 2 <= i && i <= n;
        no_factor_from(n,2) == (isp != 0 && no_factor_from(n,i)); @*/
    {
        /*@ unfold no_factor_from(n,i); @*/
        if (n%i==0) isp=0;
    }
    /*@ unfold no_factor_from(n,i); @*/
    if (isp) return x;
    return y;
}
