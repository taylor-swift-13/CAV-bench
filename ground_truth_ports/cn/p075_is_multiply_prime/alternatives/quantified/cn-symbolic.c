/*@ function [rec] (integer) strip_power(integer v,integer i) {
    i<2 || v<=i || rem(v,i)!=0 ? v : strip_power(v/i,i)
} @*/
/*@ function [rec] (integer) power_count(integer v,integer i) {
    i<2 || v<=i || rem(v,i)!=0 ? 0 : 1+power_count(v/i,i)
} @*/
/*@ function [rec] (integer) remaining(integer v,integer i) {
    i<2 || i*i>v ? 0 : power_count(v,i)+remaining(strip_power(v,i),i+1)
} @*/
/*@ function (boolean) prime_factor(integer p) {
    p >= 2 && (each (integer d: 2,24; d >= p || rem(p,d) != 0))
} @*/
/*@ function (boolean) three_primes(integer a) {
    !(each (integer p: 2,4; (each (integer q: 2,7; (each (integer r: 2,24;
        !(p <= q && q <= r && prime_factor(p) && prime_factor(q) &&
          prime_factor(r) && a == p*q*r)))))))
} @*/
int is_multiply_prime(int a)
/*@ requires 2<=a && a<100;
    let original=a;
    let v2=original;
    let v3=strip_power(v2,2);
    let v4=strip_power(v3,3);
    let v5=strip_power(v4,4);
    let v6=strip_power(v5,5);
    let v7=strip_power(v6,6);
    let v8=strip_power(v7,7);
    let v9=strip_power(v8,8);
    let expected=remaining(original,2);
    ensures (return!=0)==three_primes(original); @*/
{
    /*@ unfold strip_power(((((((v2/2)/2)/2)/2)/2)/2),2); @*/
    /*@ unfold power_count(((((((v2/2)/2)/2)/2)/2)/2),2); @*/
    /*@ unfold strip_power((((((v2/2)/2)/2)/2)/2),2); @*/
    /*@ unfold power_count((((((v2/2)/2)/2)/2)/2),2); @*/
    /*@ unfold strip_power(((((v2/2)/2)/2)/2),2); @*/
    /*@ unfold power_count(((((v2/2)/2)/2)/2),2); @*/
    /*@ unfold strip_power((((v2/2)/2)/2),2); @*/
    /*@ unfold power_count((((v2/2)/2)/2),2); @*/
    /*@ unfold strip_power(((v2/2)/2),2); @*/
    /*@ unfold power_count(((v2/2)/2),2); @*/
    /*@ unfold strip_power((v2/2),2); @*/
    /*@ unfold power_count((v2/2),2); @*/
    /*@ unfold strip_power(v2,2); @*/
    /*@ unfold power_count(v2,2); @*/
    /*@ unfold remaining(v2,2); @*/
    /*@ unfold strip_power((((v3/3)/3)/3),3); @*/
    /*@ unfold power_count((((v3/3)/3)/3),3); @*/
    /*@ unfold strip_power(((v3/3)/3),3); @*/
    /*@ unfold power_count(((v3/3)/3),3); @*/
    /*@ unfold strip_power((v3/3),3); @*/
    /*@ unfold power_count((v3/3),3); @*/
    /*@ unfold strip_power(v3,3); @*/
    /*@ unfold power_count(v3,3); @*/
    /*@ unfold remaining(v3,3); @*/
    /*@ unfold strip_power((((v4/4)/4)/4),4); @*/
    /*@ unfold power_count((((v4/4)/4)/4),4); @*/
    /*@ unfold strip_power(((v4/4)/4),4); @*/
    /*@ unfold power_count(((v4/4)/4),4); @*/
    /*@ unfold strip_power((v4/4),4); @*/
    /*@ unfold power_count((v4/4),4); @*/
    /*@ unfold strip_power(v4,4); @*/
    /*@ unfold power_count(v4,4); @*/
    /*@ unfold remaining(v4,4); @*/
    /*@ unfold strip_power(((v5/5)/5),5); @*/
    /*@ unfold power_count(((v5/5)/5),5); @*/
    /*@ unfold strip_power((v5/5),5); @*/
    /*@ unfold power_count((v5/5),5); @*/
    /*@ unfold strip_power(v5,5); @*/
    /*@ unfold power_count(v5,5); @*/
    /*@ unfold remaining(v5,5); @*/
    /*@ unfold strip_power(((v6/6)/6),6); @*/
    /*@ unfold power_count(((v6/6)/6),6); @*/
    /*@ unfold strip_power((v6/6),6); @*/
    /*@ unfold power_count((v6/6),6); @*/
    /*@ unfold strip_power(v6,6); @*/
    /*@ unfold power_count(v6,6); @*/
    /*@ unfold remaining(v6,6); @*/
    /*@ unfold strip_power(((v7/7)/7),7); @*/
    /*@ unfold power_count(((v7/7)/7),7); @*/
    /*@ unfold strip_power((v7/7),7); @*/
    /*@ unfold power_count((v7/7),7); @*/
    /*@ unfold strip_power(v7,7); @*/
    /*@ unfold power_count(v7,7); @*/
    /*@ unfold remaining(v7,7); @*/
    /*@ unfold strip_power(((v8/8)/8),8); @*/
    /*@ unfold power_count(((v8/8)/8),8); @*/
    /*@ unfold strip_power((v8/8),8); @*/
    /*@ unfold power_count((v8/8),8); @*/
    /*@ unfold strip_power(v8,8); @*/
    /*@ unfold power_count(v8,8); @*/
    /*@ unfold remaining(v8,8); @*/
    /*@ unfold strip_power(((v9/9)/9),9); @*/
    /*@ unfold power_count(((v9/9)/9),9); @*/
    /*@ unfold strip_power((v9/9),9); @*/
    /*@ unfold power_count((v9/9),9); @*/
    /*@ unfold strip_power(v9,9); @*/
    /*@ unfold power_count(v9,9); @*/
    /*@ unfold remaining(v9,9); @*/
    /*@ unfold remaining(strip_power(v9,9),10); @*/
    /*@ assert ((expected==2)==three_primes(original)); @*/
    int num=0;
    int i;
    for (i=2;i*i<=a;i++)
    /*@ inv ((expected==2)==three_primes(original)) && 2<=a && a<100 && 0<=num && num+a<=99 && 2<=i && i<=10 && num+remaining(a,i)==expected; @*/
    {
        /*@ unfold remaining(a,i); @*/
    while (a%i==0 && a>i)
        /*@ inv ((expected==2)==three_primes(original)) && 2<=a && a<100 && 0<=num && num+a<=99 && 2<=i && i<=10 && i<=9 && num+power_count(a,i)+remaining(strip_power(a,i),i+1)==expected; @*/
        {
            /*@ unfold power_count(a,i); @*/
            /*@ unfold strip_power(a,i); @*/
        a=a/i;
        num+=1;
    }
        /*@ unfold power_count(a,i); @*/
        /*@ unfold strip_power(a,i); @*/
    }
    /*@ unfold remaining(a,i); @*/
    if (num==2) return 1;
    return 0;
}
