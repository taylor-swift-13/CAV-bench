/*@ requires 1 <= n <= 46340;
    assigns \nothing;
    ensures 2*(\result > 0 ? \result : 0) == n*(n+1);
*/
int sum_to_n(int n)
{
    /*@ assert n == 2*(n/2) + n%2; */
    /*@ assert n%2 == 0 || n%2 == 1; */
    /*@ assert n%2 == 0 ==> n*(n+1) == 2*((n/2)*(n+1)); */
    /*@ assert n%2 == 1 ==> n*(n+1) == 2*(n*((n/2)+1)); */
    return n*(n+1)/2;
}
