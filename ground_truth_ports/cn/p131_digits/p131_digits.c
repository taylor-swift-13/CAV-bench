/*@ function [rec] (integer) odds(integer n,integer p,integer h) {
    n<=0 ? (h==0 ? 0 : p) :
    (rem(rem(n,10),2)==1 ? odds(n/10,p*rem(n,10),1) : odds(n/10,p,h))
} @*/
int p131_digits(int n)
/*@ requires let original = n; 1<=n; odds(n,1,0)<=2147483647;
    ensures return==odds(original,1,0);
@*/
{
    int prod=1,has=0;
    if (n == 0) return 0;
    while (n > 0)
    /*@ inv 0<=n; 1<=prod && prod<=2147483647; 0<=has && has<=1;
        ((n<=2147483647 && prod<=1) ||
         (n<=214748364 && prod<=9) ||
         (n<=21474836 && prod<=81) ||
         (n<=2147483 && prod<=729) ||
         (n<=214748 && prod<=6561) ||
         (n<=21474 && prod<=59049) ||
         (n<=2147 && prod<=531441) ||
         (n<=214 && prod<=4782969) ||
         (n<=21 && prod<=43046721) ||
         (n<=2 && prod<=387420489)); odds(n,prod,has)==odds(original,1,0);
    @*/
    {
        /*@ unfold odds(n,prod,has); @*/
        int d = n % 10;
        /*@ assert (0<=d && d<=9 && d<=n); @*/
        if (d % 2 == 1) {
            /*@ split_case d==1; @*/
            /*@ split_case d==3; @*/
            /*@ split_case d==5; @*/
            /*@ split_case d==7; @*/
            has = 1;
            prod *= d;
        }
        n /= 10;
    }
    /*@ unfold odds(n,prod,has); @*/
    if (has==0) return 0;
    return prod;
}
