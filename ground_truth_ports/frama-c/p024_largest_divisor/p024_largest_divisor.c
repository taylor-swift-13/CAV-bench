/*@ requires 2 <= n <= 2147395600;
    assigns \nothing;
    ensures 1 <= \result < n && n % \result == 0;
    ensures \forall integer d; 1 <= d < n && n % d == 0 ==> d <= \result;
*/
int largest_divisor(int n)
{
    int i;
     
    /*@ loop invariant 2 <= i <= 46340;
        loop invariant \forall integer d; 2 <= d < i ==> n % d != 0;
        loop invariant n != 2147395600 || i == 2;
        loop assigns i;
        loop variant n-i;
    */
    for (i=2;i*i<=n;i++)
        if (n%i==0) return n/i;
    return 1;
}
