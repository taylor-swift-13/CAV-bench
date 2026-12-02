/*@ logic integer magnitude(integer v) = v < 0 ? 0-v : v; */
/*@ requires -2147483648 < x; assigns \nothing; ensures \result == magnitude(x); */
int abs(int x)
{
    if (x < 0) return -x;
    else return x;
}
/*@ requires -2146689000 <= a && a <= 2146689000;
    assigns \nothing;
    ensures (\result != 0) <==> (\exists integer k; k*k*k == a);
*/
int iscuber(int a)
{
    int i;
    
    /*@ loop invariant 0 <= i <= 1290;
        loop invariant \forall integer k; 0 <= k < i ==> k*k*k < magnitude(a);
        loop assigns i;
        loop variant 1290-i;
    */
    for (i=0;i*i*i<=abs(a);i++)
        if (i*i*i==abs(a)) return 1;
    return 0;
}
