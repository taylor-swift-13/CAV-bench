/*@ logic integer factorial(integer k) = k <= 1 ? 1 : k*factorial(k-1); */
/*@ logic integer factorial_product(integer k) = k <= 0 ? 1 : factorial_product(k-1)*factorial(k); */
/*@ requires 1 <= n && n <= 8;
    assigns \nothing;
    ensures \result == factorial_product(n);
*/
long long p139_special_factorial(int n)
{
    long long fact=1,bfact=1;
    int i;
    
    /*@ loop invariant 1 <= i && i <= n+1;
        loop invariant fact == factorial(i-1);
        loop invariant bfact == factorial_product(i-1);
        loop invariant i != 1 || (fact == 1 && bfact == 1);
        loop invariant i != 2 || (fact == 1 && bfact == 1);
        loop invariant i != 3 || (fact == 2 && bfact == 2);
        loop invariant i != 4 || (fact == 6 && bfact == 12);
        loop invariant i != 5 || (fact == 24 && bfact == 288);
        loop invariant i != 6 || (fact == 120 && bfact == 34560);
        loop invariant i != 7 || (fact == 720 && bfact == 24883200);
        loop invariant i != 8 || (fact == 5040 && bfact == 125411328000);
        loop assigns i,fact,bfact;
        loop variant n+1-i;
    */
    for (i=1;i<=n;i++) {
        fact=fact*i;
        bfact=bfact*fact;
    }
    return bfact;
}
