/*@ logic integer strip_power(integer v,integer i) =
    i<2 || v<=i || v%i!=0 ? v : strip_power(v/i,i); */
/*@ logic integer power_count(integer v,integer i) =
    i<2 || v<=i || v%i!=0 ? 0 : 1+power_count(v/i,i); */
/*@ logic integer remaining(integer v,integer i) =
    i<2 || i*i>v ? 0 : power_count(v,i)+remaining(strip_power(v,i),i+1); */
/*@ predicate prime_factor(integer p) =
        p >= 2 && (\forall integer d; 2 <= d < p ==> p % d != 0);
    predicate three_primes(integer a) =
        \exists integer p,q,r; prime_factor(p) && prime_factor(q) &&
                              prime_factor(r) && a == p*q*r;
*/
/*@ lemma factor_bridge: \forall integer a; 2 <= a < 100 ==>
        (remaining(a,2) == 2 <==> three_primes(a)); */
/*@ requires 2<=a<100; assigns \nothing;
    ensures (\result!=0) <==> three_primes(\old(a)); */
int is_multiply_prime(int a)
{
    int num=0;
    int i;
    /*@ loop invariant 2<=a && a<100 && 0<=num && num+a<=99 && 2<=i && i<=10 && num+remaining(a,i)==remaining(\at(a,Pre),2);
        loop assigns i,num,a; loop variant 11-i; */
    for (i=2;i*i<=a;i++) {
    /*@ loop invariant 2<=a && a<100 && 0<=num && num+a<=99 && 2<=i && i<=10 && i<=9 && num+power_count(a,i)+remaining(strip_power(a,i),i+1)==remaining(\at(a,Pre),2);
            loop assigns a,num; loop variant a; */
        while (a%i==0 && a>i)
    {
        a=a/i;
        num+=1;
    }
    }
    if (num==2) return 1;
    return 0;
}
