/*@ predicate prime_trial(integer v) =
      2 <= v && (\forall integer d; 2 <= d && d*d <= v ==> v % d != 0);
*/
/*@ requires 2 <= n;
    assigns \nothing;
    ensures prime_trial(n) ==> \result == x;
    ensures !prime_trial(n) ==> \result == y;
*/
int p150_x_or_y(int n, int x, int y)
{
    int isp=1;
    if (n<2) isp=0;
    int i;
     
    /*@ loop invariant 2 <= i <= n;
        loop invariant (isp != 0) <==> (\forall integer d; 2 <= d < i ==> n % d != 0);
        loop invariant (i-1)*(i-1) <= n;
        loop assigns i,isp;
        loop variant n-i;
    */
    for (i=2;i<=n/i;i++)
    if (n%i==0) isp=0;
    if (isp) return x;
    return y;
}
