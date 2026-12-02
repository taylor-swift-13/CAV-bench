/*@ logic integer odds(integer n, integer p, integer h) =
    n<=0 ? (h==0 ? 0 : p) :
    ((n%10)%2==1 ? odds(n/10,p*(n%10),1) : odds(n/10,p,h)); */
/*@ requires n>=1 && odds(n,1,0)<=2147483647;
    assigns \nothing;
    ensures \result==odds(\old(n),1,0);
*/
int p131_digits(int n)
{
    int prod=1,has=0;
    if (n == 0) return 0;
    /*@ loop invariant 0<=n && 1<=prod<=2147483647 && 0<=has<=1;
        loop invariant prod*n<=\at(n,Pre);
        loop invariant odds(n,prod,has)==odds(\at(n,Pre),1,0);
        loop assigns n,prod,has; loop variant n;
    */
    while (n > 0) {
        int d = n % 10;
        /*@ assert 0<=d<=n && 0<=n/10 && 10*(n/10)<=n;
        */
        /*@ assert d*(n/10)<=n; */
        /*@ assert prod*d<=prod*n && prod*d*(n/10)<=prod*n; */
        /*@ assert odds(n,prod,has)==(d%2==1 ? odds(n/10,prod*d,1) : odds(n/10,prod,has)); */
        if (d % 2 == 1) {
            has = 1;
            prod *= d;
        }
        n /= 10;
    }
    if (has==0) return 0;
    return prod;
}
