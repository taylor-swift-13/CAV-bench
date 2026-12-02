/*@ function [rec] (integer) largest_quotient(integer v, integer d) {
    d*d > v ? 1 : (rem(v,d) == 0 ? v/d : largest_quotient(v,d+1))
} @*/
int largest_divisor(int n)
/*@ requires 2 <= n && n <= 2147395600;
    ensures return == largest_quotient(n,2);
@*/
{
    int i;
     
    for (i=2;i*i<=n;i++)
    /*@ inv {n} unchanged; 2 <= i && i <= 46340; n != 2147395600 || i == 2;
        largest_quotient(n,2) == largest_quotient(n,i); @*/
    {
        /*@ unfold largest_quotient(n,i); @*/
        if (n%i==0) return n/i;
    }
    /*@ unfold largest_quotient(n,i); @*/
    return 1;
}
