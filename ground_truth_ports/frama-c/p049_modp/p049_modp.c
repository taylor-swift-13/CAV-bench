/*@ logic integer mod_power(integer k, integer modulus) = k <= 0 ? 1 : (2*mod_power(k-1,modulus)) % modulus; */
/*@ requires 0 <= n && 2 <= p && 2*p <= 2147483647;
    assigns \nothing;
    ensures \result == mod_power(n,p);
*/
int modp(int n, int p)
{
    int out=1;
    int i;
    
    /*@ loop invariant 0 <= i && i <= n;
        loop invariant 0 <= out && out < p;
        loop invariant out == mod_power(i,p);
        loop assigns i,out;
        loop variant n-i;
    */
    for (i=0;i<n;i++)
        out=(out*2)%p;
    return out;
}
