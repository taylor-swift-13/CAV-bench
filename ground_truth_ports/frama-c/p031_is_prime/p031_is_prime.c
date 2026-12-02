/*@ predicate prime_trial(integer v) =
      2 <= v && (\forall integer d; 2 <= d && d*d <= v ==> v % d != 0);
*/
/*@ requires 0 <= n <= 2147395600;
    assigns \nothing;
    ensures (\result != 0) <==> prime_trial(n);
*/
int is_prime(int n)
{
    if (n<2) return 0;
    int i;
     
    /*@ loop invariant 2 <= i <= 46340;
        loop invariant \forall integer d; 2 <= d < i ==> n % d != 0;
        loop invariant n != 2147395600 || i == 2;
        loop assigns i;
        loop variant n-i;
    */
    for (i=2;i*i<=n;i++)
        if (n%i==0) return 0;
    return 1;
}
