/*@ function [rec] (integer) strip_power(integer v,integer i) {
    i<2 || v<=i || rem(v,i)!=0 ? v : strip_power(v/i,i)
} @*/
/*@ function [rec] (integer) power_count(integer v,integer i) {
    i<2 || v<=i || rem(v,i)!=0 ? 0 : 1+power_count(v/i,i)
} @*/
/*@ function [rec] (integer) remaining(integer v,integer i) {
    i<2 || i*i>v ? 0 : power_count(v,i)+remaining(strip_power(v,i),i+1)
} @*/
int is_multiply_prime(int a)
/*@ requires 2<=a && a<100; let expected=remaining(a,2); ensures (return!=0)==(expected==2); @*/
{
    int num=0;
    int i;
    for (i=2;i*i<=a;i++)
    /*@ inv 2<=a && a<100 && 0<=num && num+a<=99 && 2<=i && i<=10 && num+remaining(a,i)==expected; @*/
    {
        /*@ unfold remaining(a,i); @*/
    while (a%i==0 && a>i)
        /*@ inv 2<=a && a<100 && 0<=num && num+a<=99 && 2<=i && i<=10 && i<=9 && num+power_count(a,i)+remaining(strip_power(a,i),i+1)==expected; @*/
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
