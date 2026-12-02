/*@ function [rec] (integer) decimal_power(integer k) { k <= 0 ? 1 : 10*decimal_power(k-1) } @*/
int starts_one_ends(int n)
/*@ requires 1 <= n && n <= 9;
    ensures return == (n == 1 ? 1 : 18*decimal_power(n-2));
@*/
{
    if (n<1) return 0;
    if (n==1) return 1;
    int out=18;
    int i;
    
    /*@ unfold decimal_power(0); @*/
    /*@ unfold decimal_power(1); @*/
    /*@ unfold decimal_power(2); @*/
    /*@ unfold decimal_power(3); @*/
    /*@ unfold decimal_power(4); @*/
    /*@ unfold decimal_power(5); @*/
    /*@ unfold decimal_power(6); @*/
    /*@ unfold decimal_power(7); @*/
    for (i=2;i<n;i++)
    /*@ inv 2 <= i && i <= n;
        out == 18*decimal_power(i-2);
        {n} unchanged;
        i != 2 || out == 18;
        i != 3 || out == 180;
        i != 4 || out == 1800;
        i != 5 || out == 18000;
        i != 6 || out == 180000;
        i != 7 || out == 1800000;
        i != 8 || out == 18000000;
    @*/ {
        /*@ unfold decimal_power(i-1); @*/
        /*@ split_case i == 2; @*/
        /*@ split_case i == 3; @*/
        /*@ split_case i == 4; @*/
        /*@ split_case i == 5; @*/
        /*@ split_case i == 6; @*/
        /*@ split_case i == 7; @*/
        out=out*10;
    }
    return out;
}
