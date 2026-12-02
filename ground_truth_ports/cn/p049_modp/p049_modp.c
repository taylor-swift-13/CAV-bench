/*@ function [rec] (integer) mod_power(integer k, integer modulus) { k <= 0 ? 1 : rem(2*mod_power(k-1,modulus),modulus) } @*/
int modp(int n, int p)
/*@ requires 0 <= n && 2 <= p && 2*p <= 2147483647;
    ensures return == mod_power(n,p);
@*/
{
    int out=1;
    int i;
    
    /*@ unfold mod_power(0,p); @*/
    for (i=0;i<n;i++)
    /*@ inv 0 <= i && i <= n;
        0 <= out && out < p;
        out == mod_power(i,p);
        {n} unchanged;
        {p} unchanged;
    @*/ {
        /*@ unfold mod_power(i+1,p); @*/
        out=(out*2)%p;
    }
    return out;
}
