/*@ logic integer composite_from(integer v,integer i) =
    i<2 || v<2 || i>v/i ? 0 : (v%i==0 ? 1 : composite_from(v,i+1)); */
/*@ logic integer strip_factor(integer v,integer i) =
    i<2 || v<=i || v%i!=0 ? v : strip_factor(v/i,i); */
/*@ logic integer last_factor(integer v,integer i) =
    i<2 || v<2 || i>v/i ? v : last_factor(strip_factor(v,i),i+1); */
/*@ requires 2<=n<=2147483647 && composite_from(n,2)==1; assigns \nothing; ensures \result==last_factor(\old(n),2); */
int largest_prime_factor(int n)
{
    int i;
    /*@ loop invariant 2<=n && n<=2147483647 && 2<=i && i<=46341 && last_factor(n,i)==last_factor(\at(n,Pre),2);
        loop assigns i,n; loop variant 46342-i; */
    for (i=2;i<=n/i;i++) {
    /*@ loop invariant 2<=n && n<=2147483647 && 2<=i && i<=46340 && last_factor(strip_factor(n,i),i+1)==last_factor(\at(n,Pre),2);
            loop assigns n; loop variant n; */
        while (n%i==0 && n>i) {
            n=n/i;
        }
    }
    return n;
}
