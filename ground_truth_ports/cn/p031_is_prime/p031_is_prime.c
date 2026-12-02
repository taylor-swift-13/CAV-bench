/*@ function [rec] (boolean) no_factor_from(integer v, integer d) {
    d*d > v ? true : rem(v,d) != 0 && no_factor_from(v,d+1)
} @*/
int is_prime(int n)
/*@ requires 0 <= n && n <= 2147395600;
    ensures (return != 0) == (2 <= n && no_factor_from(n,2));
@*/
{
    if (n<2) return 0;
    int i;
     
    for (i=2;i*i<=n;i++)
    /*@ inv {n} unchanged; 2 <= n; 2 <= i && i <= 46340; n != 2147395600 || i == 2;
        no_factor_from(n,2) == no_factor_from(n,i); @*/
    {
        /*@ unfold no_factor_from(n,i); @*/
        if (n%i==0) return 0;
    }
    /*@ unfold no_factor_from(n,i); @*/
    return 1;
}
