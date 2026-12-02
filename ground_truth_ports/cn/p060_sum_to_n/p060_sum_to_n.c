int sum_to_n(int n)
/*@ requires 1 <= n && n <= 46340;
    ensures return == (n*(n+1))/2;
@*/
{
    /*@ assert (0<n*(n+1) && n*(n+1)<=2147441940); @*/
    return n*(n+1)/2;
}
