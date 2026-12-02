/*@ logic integer decimal_power(integer k) = k <= 0 ? 1 : 10*decimal_power(k-1); */
/*@ requires 1 <= n && n <= 9;
    assigns \nothing;
    ensures \result == (n == 1 ? 1 : 18*decimal_power(n-2));
*/
int starts_one_ends(int n)
{
    if (n<1) return 0;
    if (n==1) return 1;
    int out=18;
    int i;
    
    /*@ loop invariant 2 <= i && i <= n;
        loop invariant out == 18*decimal_power(i-2);
        loop invariant i != 2 || out == 18;
        loop invariant i != 3 || out == 180;
        loop invariant i != 4 || out == 1800;
        loop invariant i != 5 || out == 18000;
        loop invariant i != 6 || out == 180000;
        loop invariant i != 7 || out == 1800000;
        loop invariant i != 8 || out == 18000000;
        loop assigns i,out;
        loop variant n-i;
    */
    for (i=2;i<n;i++)
        out=out*10;
    return out;
}
