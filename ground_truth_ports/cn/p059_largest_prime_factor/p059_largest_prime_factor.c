/*@ function [rec] (integer) composite_from(integer v,integer i) {
    i<2 || v<2 || i>v/i ? 0 : (rem(v,i)==0 ? 1 : composite_from(v,i+1))
} @*/
/*@ function [rec] (integer) strip_factor(integer v,integer i) {
    i<2 || v<=i || rem(v,i)!=0 ? v : strip_factor(v/i,i)
} @*/
/*@ function [rec] (integer) last_factor(integer v,integer i) {
    i<2 || v<2 || i>v/i ? v : last_factor(strip_factor(v,i),i+1)
} @*/
int largest_prime_factor(int n)
/*@ requires 2<=n && n<=2147483647; composite_from(n,2)==1; let largest=last_factor(n,2); ensures return==largest; @*/
{
    int i;
    for (i=2;i<=n/i;i++)
    /*@ inv 2<=n && n<=2147483647 && 2<=i && i<=46341 && last_factor(n,i)==largest; @*/
    {
        /*@ unfold last_factor(n,i); @*/
    while (n%i==0 && n>i)
        /*@ inv 2<=n && n<=2147483647 && 2<=i && i<=46340 && last_factor(strip_factor(n,i),i+1)==largest; @*/
        {
            /*@ unfold strip_factor(n,i); @*/
            n=n/i;
        }
        /*@ unfold strip_factor(n,i); @*/
    }
    /*@ unfold last_factor(n,i); @*/
    return n;
}
