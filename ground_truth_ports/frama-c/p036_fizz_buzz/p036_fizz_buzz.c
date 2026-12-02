/*@ logic integer sevens(integer q) =
    q<=0 ? 0 : (q%10==7 ? 1 : 0)+sevens(q/10);
    logic integer fizz(integer n) =
    n<=0 ? 0 : fizz(n-1)+((n-1)%11==0 || (n-1)%13==0 ? sevens(n-1) : 0); */
/*@ lemma sevens_nonnegative: \forall integer q; 0<=q ==> 0<=sevens(q); */
/*@ assigns \nothing;
    ensures \result==fizz(n);
*/
int fizz_buzz(int n)
{
    int count = 0;
    int i;
    int q;
    /*@ loop invariant 0<=i && (i<=n || i==0) && 0<=count && count==fizz(i);
        loop assigns i,count,q; loop variant n-i; */
    for (i = 0; i < n; i++) {
        /*@ assert reference_bound: fizz(i+1)<=2147483647; */
        /*@ assert fizz(i+1)==fizz(i)+(i%11==0 || i%13==0 ? sevens(i) : 0); */
    if (i % 11 == 0)
    {
        q = i;
        /*@ loop invariant 0<=q<=i && 0<=count && fizz(i)+sevens(i)<=2147483647;
            loop invariant count+sevens(q)==fizz(i)+sevens(i);
            loop assigns count,q; loop variant q;
        */
        while (q > 0)
        {
            /*@ assert sevens(q)==(q%10==7 ? 1 : 0)+sevens(q/10); */
            if (q % 10 == 7) count += 1;
            q = q / 10;
        }
    }
    else if (i % 13 == 0)
    {
        q = i;
        /*@ loop invariant 0<=q<=i && 0<=count && fizz(i)+sevens(i)<=2147483647;
            loop invariant count+sevens(q)==fizz(i)+sevens(i);
            loop assigns count,q; loop variant q;
        */
        while (q > 0)
        {
            /*@ assert sevens(q)==(q%10==7 ? 1 : 0)+sevens(q/10); */
            if (q % 10 == 7) count += 1;
            q = q / 10;
        }
    }
    }
    return count;
}
